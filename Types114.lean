module
public import Main113
public import Positive84

@[expose] public section

/-! The reference type and word distributions for the independent
profile and the one-coordinate validity event. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def flat114 (q : ℕ) (_ _ : Fin q) := 1/(q:ℝ)^2

def productWord114 (d : ℕ) (a : Cell q) (z : Fin d → Cell q) :=
  if valid a z then 1 / ((univ.filter (fun z : Fin d → Cell q => valid a z)).card:ℝ) else 0

def validOne114 (a : Fin q) (z : Fin d → Fin q) :=
  (∀ i, z i ≠ a) ∧ ∀ j ≠ a, ∃ i, z i = j

end PaperB.Overlap107
#print axioms PaperB.Overlap107.productWord114
