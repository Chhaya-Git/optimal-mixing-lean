module
public import Path111

@[expose] public section

/-! Interpolate a joint law from the product of its marginals. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def product111 (t : Cell q → ℝ) (b : Cell q) :=
  lineRow t b.1 * lineCol t b.2

def change111 (t : Cell q → ℝ) (b : Cell q) :=
  t b - product111 t b

def mix111 (t : Cell q → ℝ) (u : ℝ) (b : Cell q) :=
  product111 t b + u*change111 t b

def marked111 (E : (Fin d → Cell q) → Prop) (t : Cell q → ℝ) (u : ℝ) : ℝ :=
  ∑ z : Fin d → Cell q, if E z then
    ∑ i : Fin d, change111 t (z i) * ∏ j ∈ univ.erase i, mix111 t u (z j)
    else 0

@[simp] theorem mix111_zero (t : Cell q → ℝ) : mix111 t 0 = product111 t := by
  ext b
  simp [mix111]

@[simp] theorem mix111_one (t : Cell q → ℝ) : mix111 t 1 = t := by
  ext b
  simp [mix111,change111]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mix111_one

