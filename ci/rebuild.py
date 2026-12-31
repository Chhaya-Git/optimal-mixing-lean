"""Build the full colouring proof from source under 'lake env' with bounded parallelism."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import graphlib
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
OUT = ROOT / ".lake" / "paper-proof"
LOG = ROOT / "build-record"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'.+?' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
sources = {p.stem: p.read_text(encoding="utf-8") for p in ROOT.glob("*.lean")}
imports = {n: set(re.findall(r"^public import (\S+)", s, re.M)) for n, s in sources.items()}
deps = {n: {i for i in imps if i != "Mathlib" and not i.startswith("Mathlib.")} for n, imps in imports.items()}
requests = {n: len(re.findall(r"^#print axioms ", s, re.M)) for n, s in sources.items()}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def check_sources():
    require(len(sources) == 2275, f"Unexpected module count {len(sources)}")
    require(not deps["Challenge"], "The statement must be independent of the proof")
    require(sum(requests.values()) == 4720, "Axiom request count changed")
    for n, s in sources.items():
        require(s.startswith("module\n") and len(s.splitlines()) <= 10000, n)
        require(deps[n] <= sources.keys(), f"{n} has unrecognised imports {deps[n] - sources.keys()}")
        require(s.count("sorry") == (5 if n == "Challenge" else 0), f"Check placeholders in {n}")
    closure = set()
    pending = ["Solution"]
    while pending:
        n = pending.pop()
        if n not in closure:
            closure.add(n)
            pending.extend(deps[n])
    require(closure == sources.keys() - {"Challenge"}, "Incorrect Solution import closure")
    tuple(graphlib.TopologicalSorter(deps).static_order())
    print("Solution imports all 2,273 proof modules. Challenge is independent.", flush=True)


def check_reports(n, stdout):
    reports = REPORT.findall(stdout)
    require(len(reports) == requests[n], f"{n} produced {len(reports)} of {requests[n]} axiom reports")
    for report in reports:
        require(not report or set(map(str.strip, report.split(","))) <= ALLOWED, f"{n} uses {report}")
    return len(reports)


def compile_one(n):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(OUT), env["LEAN_PATH"]])
    env["LEAN_NUM_THREADS"] = "2"
    result = subprocess.run(["lean", "-o", str(OUT / (n + ".olean")), n + ".lean"],
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = result.stdout
    (LOG / f"{n}.log").write_text(out)
    try:
        require(result.returncode == 0, f"{n} compiler exit code {result.returncode}")
        require((OUT / f"{n}.olean").is_file(), f"No compiled module for {n}")
        if n != "Challenge":
            require("sorryAx" not in out and "uses "+chr(96)+"sorry" not in out, f"Unproved claim in {n}")
        checked = check_reports(n, out)
        if n in {"Main153", "JSMain157", "Solution", "Challenge"}:
            print(out[-3500:], flush=True)
        return checked
    except RuntimeError as e:
        print(f"::error file={n}.lean::{e}", flush=True)
        # Warnings can fill the first pages before the first diagnostic.
        errors = list(re.finditer(r"^.*?: error(?:\([^)]*\))?:", out, re.M))
        if errors:
            for i, error in enumerate(errors[:15]):
                end = errors[i + 1].start() if i + 1 < len(errors) else len(out)
                print(out[error.start():min(end, error.start() + 4000)], flush=True)
        else:
            print(out[-6000:], flush=True)
        raise


def record_definitions():
    """Keep both elaborations for diagnosing Comparator's first mismatched constant."""
    commands = ["set_option pp.all true", "set_option pp.proofs true"]
    namespaces = []
    for line in sources["Challenge"].splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end ") and namespaces:
            namespaces.pop()
        elif line.startswith(("def ", "abbrev ", "lemma ", "structure ")):
            commands.append("#print " + ".".join([*namespaces, line.split()[1]]))

    # Import separately. Each environment must supply its own declarations.
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(OUT), env["LEAN_PATH"]])
    for name in ("Challenge", "Solution"):
        with (LOG / f"{name}-definitions.txt").open("w") as output:
            result = subprocess.run(["lean", "--stdin"], env=env, text=True,
                                    input="\n".join([f"import {name}", *commands, ""]),
                                    stdout=output, stderr=subprocess.STDOUT)
        if result.returncode:
            print(f"::warning::Incomplete diagnostic listing for {name}", flush=True)


def compile_all(jobs):
    require(1 <= jobs <= 4, "Use one to four compiler processes")
    require(not OUT.exists(), "Run with a fresh .lake/paper-proof directory")
    OUT.mkdir(parents=True)
    LOG.mkdir(exist_ok=True)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require(re.search(r"\bversion 4\.37\.1(?:,|\s|\))", version), version)
    manifest = json.loads(Path("lake-manifest.json").read_text())
    records = [version, os.getenv("GITHUB_SHA", "local")]
    for package in manifest["packages"]:
        rev = subprocess.check_output(["git", "-C", ".lake/packages/" + package["name"],
                                       "rev-parse", "HEAD"], text=True).strip()
        require(rev == package["rev"], "Dependency mismatch " + package["name"])
        records.append(package["name"] + " " + rev)
    (LOG / "environment.txt").write_text("\n".join(records) + "\n")
    (LOG / "sources.sha256").write_text("".join(
        f"{hashlib.sha256(Path(n+'.lean').read_bytes()).hexdigest()}  {n}.lean\n" for n in sorted(sources)))
    start = time.monotonic()
    checked = 0
    done, failures, running = set(), {}, {}
    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    ready = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while True:
            ready.extend(graph.get_ready())
            ready.sort(key=lambda n: (n != "Challenge", "Mathlib" in imports[n], n))
            while ready and len(running) < jobs and len(failures) < 15:
                n = ready.pop(0)
                running[pool.submit(compile_one, n)] = n
            if not running:
                break
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                n = running.pop(future)
                try:
                    checked += future.result()
                except Exception as e:
                    failures[n] = str(e)
                    continue
                graph.done(n)
                done.add(n)
                if len(done) <= 5 or len(done) % 25 == 0 or n in {"Challenge","Main153","JSMain157","Solution"}:
                    print(f"{len(done)}/{len(sources)} modules, {checked} reports, "
                          f"{time.monotonic()-start:.0f}s, last completed {n}", flush=True)
    summary = {"completed": len(done), "total": len(sources), "axiom_reports": checked,
               "errors": failures, "unbuilt": sorted(sources.keys() - done - failures.keys())}
    (LOG / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("Completed",len(done),"modules. Failed modules:", failures, flush=True)
    require(not failures and done == sources.keys(), "Rebuild incomplete. See build-record/summary.json")
    require(checked == sum(requests.values()), "Missing axiom reports")
    print(f"Compiled all {len(done)} modules. Checked {checked} axiom reports.", flush=True)


if __name__ == "__main__":
    check_sources()
    if "--check-sources" not in sys.argv:
        compile_all(int(os.environ.get("PAPER_JOBS", "3")))
        record_definitions()
