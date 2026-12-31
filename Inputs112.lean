module
public import Move112

@[expose] public section

/-! A scalar sufficient condition for adding a single required label.
The number of additional draws N is fixed in the entire induction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def K112 (q : ℕ) (ℓ : ℝ) := 1 + 128*ℓ/(q:ℝ)

def CanDrop112 (d N : ℕ) (K p : ℝ) : Prop :=
  0 < 1-p ∧ 0 < 1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2)) ∧
    K*(1-p)^d*(K^2)^N ≤ (K-1)*(1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.CanDrop112
