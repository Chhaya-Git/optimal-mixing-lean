module
public import Compatibility107

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

def R (x : Fin q → Fin q → ℝ) (i j : Fin q) := (q:ℝ)*x i j
def rowS (x : Fin q → Fin q → ℝ) (i : Fin q) := ∑ j, (R x i j - 1/q)^2
def matched (x : Fin q → Fin q → ℝ) (i : Fin q) := ∃ j, 99/100 ≤ R x i j
def J (x : Fin q → Fin q → ℝ) := univ.filter (matched x)
def tiny (x : Fin q → Fin q → ℝ) (i j : Fin q) := R x i j ≤ 1/(2*q)
def tinyCount (x : Fin q → Fin q → ℝ) : ℕ :=
  ∑ i ∈ (J x)ᶜ, ((J x).filter (tiny x i)).card

end PaperB.Overlap107
