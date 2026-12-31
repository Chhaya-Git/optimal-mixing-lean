module
public import Greedy145

@[expose] public section

/-! Expose a vertex by permuting just those stubs outside its strict prefix. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50 GraphBM50
variable {n d m k : ℕ} {v : Fin n}

abbrev Unseen145 (v : Fin n) (d : ℕ) := {p : Fin n × Fin d // v ≤ p.1}

def row145 (v : Fin n) (d : ℕ) : Fin d ↪ Unseen145 v d :=
  ⟨fun j => ⟨(v,j),le_rfl⟩,fun _ _ h => congrArg (fun p => p.val.2) h⟩

def shift145 (e : Deals (Fin n) d m) (σ : Equiv.Perm (Unseen145 v d)) :
    Deals (Fin n) d m := e.trans (Equiv.Perm.ofSubtype σ).symm

def past145 (e : Deals (Fin n) d m) (k : ℕ) (v : Fin n) (p : Unseen145 v d) :
    Option (Fin k) :=
  let y := source e (mate (e.symm p.val))
  if y < v then greedy145 (network (source e)) k y else none

def miss145 (k : ℕ) (v : Fin n) (e : Deals (Fin n) d m) :=
  greedy145 (network (source e)) k v = none

theorem row_val145 (v : Fin n) (d : ℕ) (j : Fin d) : (row145 v d j).val = (v,j) := rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_val145
