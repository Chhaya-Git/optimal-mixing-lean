# Optimal mixing and the connectivity threshold for random regular graph colourings

Magnús M. Halldórsson and Chhaya Trehan

**Unverified port to Lean 4.37.1.** The [released Lean 4.34.1 project](https://github.com/magnusmhalldorsson/entropy-random-restrictions/tree/1bb5979112d4b7735aa8fca36071fa553251b6cf/optimal-mixing) has clean rebuild and kernel replay records for `Main153` and `JSMain157`. This project targets Lean 4.37.1 and the matching Mathlib release. [GitHub Actions](https://github.com/Chhaya-Git/optimal-mixing-lean/actions) records the build attempts for this port. It has yet to pass the full rebuild and the independent Palomar comparison.

## The question

Suppose we can change the colour of just one vertex at a time. How many colours allow us to reach every proper colouring from every starting point? On a uniformly random simple labelled regular graph, an isolated colouring can prevent us from moving at all. Once we add a colour, we may be able to connect the whole space. The paper identifies the first connected palette for almost all sufficiently large fixed degrees and bounds the time needed to sample a colouring.

The graph has `n` labelled vertices of degree `d`, with `nd` even. One heat-bath update chooses a uniform vertex and then a uniform colour absent from its neighbours. The choice may retain the old colour. Such self-loops do not change which colourings can reach one another. Mixing time is measured in individual updates and uses the worst starting state.

## What the comparison asks Lean to check

All five declarations belong to `PaperB.Overlap107`. The graph sample space is specified by membership in the entire finite set of simple regular graphs. The fixed-degree probability limit is taken along admissible sizes. The fraction is zero for an empty sample space under Lean's division convention. The limit concerns large sizes.

| Declaration | Mathematical content | Underlying result |
| --- | --- | --- |
| `sparseExceptions` | If log D is at least 100, at most 2D/log D degrees up to D have a palette between the endpoints. | `density140` |
| `fixedTests` | For every sufficiently large fixed degree, a single high-probability event gives the exponential isolation count, the functional inequalities, relative error and the matching order of total variation mixing in the specified ranges. | `main153` |
| `connectivityWindow` | Every feasible palette through a has at least q! components. All palettes from b upwards mix rapidly. The first connected palette is a+1 or b, and every larger palette is connected. | `transition157` |
| `firstConnected` | For typical degrees, the strict finite surjection test gives the last isolated palette. The next integer is the first connected palette. | `first157` |
| `growingDegrees` | Uniformly for sufficiently large degrees with d⁶ log d ≤ n, the total variation time above the upper endpoint has coefficient O(d³(log d)¹¹). Both functional inequalities apply through 2d. | `growing157` |

The isolation condition in the band is s ≥ exp(−(log d)²/10). The rapid-side cutoff in the band is s ≤ −1/q. At exceptional degrees the tests leave the intermediate palette undecided. For palettes above 2d the uniform conclusion concerns total variation. The five comparisons omit the separate distributional limit and the sampler. The original formalisation covers sampler accuracy and leaves machine operation counts outside its scope.

## Sources and review

Section 20.2 of the [paper](https://github.com/magnusmhalldorsson/entropy-random-restrictions/blob/1bb5979112d4b7735aa8fca36071fa553251b6cf/optimal-mixing/Optimal-mixing.pdf) identifies the original results and the scope of the verification. The proof for smaller palettes uses the frozen-core method from [Jenssen and Schiller, Theorem 1.1 and Lemma 24.1](https://hexagonmath.org/2612.10244v1). The formalisation proves the component estimate needed here in `below157`. It does not assume that estimate as an axiom or claim to formalise the entire earlier paper.

The authors developed the mathematics with assistance from OpenAI Astra. AI tools assisted with the proofs, manuscript, Lean development and port. The authors have checked and understood parts of the argument. The original verification reported only `propext`, `Classical.choice` and `Quot.sound`. These are also the only axioms permitted in `comparator.json`.

The 2,273 original proof modules are present as Lean files. The port adds module headers, public imports and exposed sections. The statement file imports only Mathlib. Its five deliberate `by sorry` placeholders are the destinations for comparison. `Solution.lean` imports the proof development independently and supplies the five proofs. The solution never imports the statement module.

## Rebuilding the candidate

The clean build checks all 2,273 proof modules, the independent statement file and the solution. It checks the axiom reports and then asks the kernel to replay the solution and everything it imports. It requires the Lean release in `lean-toolchain`, the pinned dependencies and Python 3.10 or later. Start in a fresh checkout.

```sh
lean --version
lake exe cache get
lake env python3 ci/rebuild.py
lake env bash -c 'export LEAN_PATH="$PWD/.lake/paper-proof:$LEAN_PATH" && LEAN_NUM_THREADS=1 leanchecker -v --fresh Solution'
```

The checker records the dependency versions, source hashes, compiler output and a summary in `build-record/`. The five intentional comparison placeholders belong only to `Challenge.lean`. A separate conventional build uses `lake build Challenge Solution`. Palomar runs its own checks on a specified commit.

The code in this project is licensed under Apache 2.0. The paper is licensed separately under CC BY 4.0.
