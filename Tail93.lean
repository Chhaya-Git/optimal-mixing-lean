module
public import Coupons38

@[expose] public section

namespace PaperB.Redraw93
open Finset Real

private lemma log_two : log 2 ≤ 3/4 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≤ (23/20 : ℝ)^5)
  rw [log_pow] at h
  norm_num at h
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23/20)]

/-- If every tested colour has absence probability at least c/ℓ,
the chance that at most half the resulting lower bound survives
decays exponentially in that bound. -/
theorem few {C : Type*} [Fintype C] (qs : List (Coupon.Draw C)) (S : Finset C)
    {c ℓ : ℝ} (hc : 0 < c) (hl : 0 < ℓ) (h : ∀ i ∈ S, c/ℓ ≤ Coupon.miss qs i) :
    Coupon.run (Coupon.small (c*S.card/(2*ℓ))) qs S ≤ exp (-c*S.card/(8*ℓ)) := by
  refine (Coupon.lower_tail qs S _ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
    (exp_le_exp.mpr ?_)
  rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hs
  have hr := mul_le_mul_of_nonneg_right log_two (by positivity : 0 ≤ c*S.card/(2*ℓ))
  apply (sub_le_sub hr (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1-2⁻¹))).trans_eq
  ring

end PaperB.Redraw93

#print axioms PaperB.Redraw93.few
