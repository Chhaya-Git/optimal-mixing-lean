module
public import Tangent84

@[expose] public section

noncomputable section
namespace PaperB.Draw84
open Real

/-- Convert the logarithmic tangent estimate to both ratios in the
induction. The subtracted term costs at most one further unit of t. -/
theorem ratio_step {a b B U V t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ 1/20) (hB : 0 < B) (hU : 0 < U) (hV : V ≤ U)
    (htan : log U ≤ log B + 2*t) (hb : b = B-a*U) :
    V ≤ (1+10*t)*b ∧ U ≤ (1+4*t)*B := by
  have ht0 := ha.trans hat
  have hlog := log_le_sub_one_of_pos (div_pos hB hU)
  rw [log_div hB.ne' hU.ne'] at hlog
  have hBU : (1 - 2*t)*U ≤ B :=
    (le_div_iff₀ hU).mp (by linarith only [hlog, htan])
  have hbU : (1 - 3*t)*U ≤ b := by
    rw [hb]
    linarith only [hBU, mul_le_mul_of_nonneg_right hat hU.le]
  constructor
  · refine hV.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hbU (by positivity)))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hU.le (by nlinarith)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hBU (by positivity))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hU.le (by nlinarith)

end PaperB.Draw84
#print axioms PaperB.Draw84.ratio_step
