module
public import Tangent84

@[expose] public section

namespace PaperB.Draw84
open Real

/-- The change in log coverage on imposing one extra requirement,
when the probability of missing it is small. -/
theorem increment_log {a b B U t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ 1/20) (hB : 0 < B) (hb : 0 < b) (hu : B ≤ U)
    (hv : U ≤ (1+4*t)*B) (he : b = B-a*U) :
    log B - log b ∈ Set.Icc a (a*(1+10*t)) := by
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hb hB)
    rw [log_div hb.ne' hB.ne'] at h
    have hratio : b/B ≤ 1-a := (div_le_iff₀ hB).mpr (by
      linarith only [he, mul_le_mul_of_nonneg_left hu ha])
    linarith only [hratio, h]
  · have ht₀ := ha.trans hat
    have hU : U ≤ 2*B := hv.trans (mul_le_mul_of_nonneg_right (by linarith) hB.le)
    have hl : (1-2*t)*B ≤ b := by
      linarith only [he, mul_le_mul hat hU (hB.le.trans hu) ht₀]
    have hc : 1+4*t ≤ (1+10*t)*(1-2*t) := by
      nlinarith [mul_le_mul_of_nonneg_right ht ht₀]
    have hh : U ≤ (1+10*t)*b := calc
      U ≤ (1+4*t)*B := hv
      _ ≤ (1+10*t)*(1-2*t)*B := mul_le_mul_of_nonneg_right hc hB.le
      _ ≤ (1+10*t)*b := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hl (by linarith)
    rw [← log_div hB.ne' hb.ne']
    apply (log_le_sub_one_of_pos (div_pos hB hb)).trans
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hb).mpr
    linarith only [he, mul_le_mul_of_nonneg_left hh ha]

end PaperB.Draw84
#print axioms PaperB.Draw84.increment_log
