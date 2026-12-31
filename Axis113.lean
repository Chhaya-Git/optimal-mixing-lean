module
public import Main112
public import Bounds113

@[expose] public section

/-! Linearization with the marginal probabilities held fixed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

def axis113 (D : ℕ) (I : Finset (Fin q)) (p : Fin q → ℝ) (i : Fin q) :=
  if i ∈ I then exp (-(D:ℝ)*p i) else 0

def baseCell113 (D : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (b : Cell q) :=
  slope111 D t b * (axis113 D I (lineRow t) b.1 * axis113 D J (lineCol t) b.2)

def flagged113 (t : Cell q → ℝ) (b : Cell q) :=
  (∃ i, (i,b.2) ∈ largeCells t) ∨ (∃ j, (b.1,j) ∈ largeCells t)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.baseCell113
