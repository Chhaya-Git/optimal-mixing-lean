module
public import Mix111

@[expose] public section

/-! The requirement sets may be strict subsets of the permitted colours.
In particular a label of very small marginal mass may be left out. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def needs111 (I : Finset (Fin q)) (w : Fin d → Fin q) := ∀ i ∈ I, ∃ k, w k = i

def cover111 (I J : Finset (Fin q)) (z : Fin d → Cell q) :=
  needs111 I (fun k => (z k).1) ∧ needs111 J (fun k => (z k).2)

def lack111 (I : Finset (Fin q)) (w : Fin d → Fin q) :=
  I.filter (fun i => ∀ k, w k ≠ i)

def pattern111 (I J A B : Finset (Fin q)) (z : Fin d → Cell q) :=
  lack111 I (fun k => (z k).1) = A ∧ lack111 J (fun k => (z k).2) = B

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cover111
#print axioms PaperB.Overlap107.pattern111
