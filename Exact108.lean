module
public import ExactRows108

@[expose] public section

/-! Keep the exact single-cover probability when comparing the pair
rate to the isolated-colouring rate near a permutation. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem exact_rows (H : Balanced x) {r : ℝ} (hd : (d:ℝ) = r*q) :
    -info x + (d:ℝ)/2 * log (1 + dev x/((q:ℝ)-1)^2) ≤
      -log q - (d:ℝ)/2 * log (1-1/(q:ℝ)) +
        1/(q:ℝ) * ∑ i, (entropy (R x i) - r/2 * (1 - ∑ j, (R x i j)^2)) := by
  have hq : 0 < (q:ℝ) := by linarith only [size H]
  have h := mul_le_mul_of_nonneg_left (overlap_log H) (show 0 ≤ (d:ℝ)/2 by positivity)
  have hw (z : ℝ) : (d:ℝ)/2 * (z/(q:ℝ)^2) = 1/(q:ℝ) * (r/2*z) := by
    rw [hd]
    field_simp
  rw [mul_sub,hw] at h
  rw [sum_sub_distrib,←mul_sum,mul_sub,info_rows H]
  linarith only [h]

variable (D : Profile x P)
include D

theorem Profile.correction_single :
    correction x P =
      (∑ a, cell x a * log (pairHit x P a / Draw84.p d (q-1))) - log (Draw84.p d (q-1)) := by
  have h (a : Cell q) : cell x a * log (pairHit x P a / Draw84.p d (q-1)) =
      cell x a * log (pairHit x P a) - cell x a * log (Draw84.p d (q-1)) := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    rw [log_div (D.hit_pos a ha).ne' D.p_pos.ne',mul_sub]
  simp only [D.correction_eq,h,sum_sub_distrib,←sum_mul,(cell_law D.bal).total,one_mul]
  ring

/-- Equation (exact), with the last term kept as a sum over source cells. -/
theorem Profile.exact_rate {r : ℝ} (hd : (d:ℝ) = r*q) :
    phi x P - 2 * Draw84.rate d q ≤
      -Draw84.rate d q +
        1/(q:ℝ) * (∑ i, (entropy (R x i) - r/2 * (1 - ∑ j, (R x i j)^2))) -
        (d:ℝ)/2 * hbar x P +
        ∑ a, cell x a * log (pairHit x P a / Draw84.p d (q-1)) := by
  refine D.rate.trans ?_
  rw [D.correction_single,Draw84.rate]
  linarith only [exact_rows D.bal hd]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.exact_rows
#print axioms PaperB.Overlap107.Profile.correction_single
#print axioms PaperB.Overlap107.Profile.exact_rate
