module
public import Cost107

@[expose] public section

/-! The pair-rate inequality for every balanced reversible law
of valid words, including source tables with zero entries. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable (D : Profile x P)
include D

theorem Profile.rate :
    phi x P - 2*Draw84.rate d q ≤
      -info x + (d:ℝ)/2 * log (1 + dev x/((q:ℝ)-1)^2) -
        (d:ℝ)/2 * hbar x P + correction x P := by
  rw [phi,D.chain,D.correction_eq,Draw84.rate]
  linarith only [D.split_sum,information x,
    mul_le_mul_of_nonneg_left D.cross_bound (Nat.cast_nonneg (α:=ℝ) d)]

theorem Profile.linear :
    phi x P - 2*Draw84.rate d q ≤
      -info x + (d:ℝ)/2 * (dev x/((q:ℝ)-1)^2) -
        (d:ℝ)/2 * hbar x P + correction x P := by
  have hs : 0 ≤ dev x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + dev x/((q:ℝ)-1)^2)
  linarith only [D.rate,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.rate
#print axioms PaperB.Overlap107.Profile.linear
