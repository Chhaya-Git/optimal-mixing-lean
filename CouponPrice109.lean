module
public import Average109

@[expose] public section

/-! The same additive price works for all rows. It is charged before
using the lower bound on the mass of an unmatched row. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {ℓ r : ℝ}

theorem Scale.coupon_rate109 (H : Scale d q ℓ r) : 1000000 ≤ r := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have h := log_le_log (by positivity) H.upper
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at h
  have h' := log_le_sub_one_of_pos (show 0 < ℓ/10 by positivity)
  rw [log_div hℓ.ne' (by norm_num)] at h'
  linarith only [h,h',H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

/-- Add the lost mass and the Hellinger error before applying the
one-column hit function. -/
theorem coupon_price109 {y z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : 9/10*y ≤ z+w) :
    1-exp (-(9/10*y)) ≤ 1-exp (-z) + w := by
  have h₁ := exp_le_exp.mpr (neg_le_neg h)
  rw [neg_add,exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-w)) (exp_pos (-z)).le
  have h₃ := mul_le_of_le_one_right hw (exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  linarith only [h₁,h₂,h₃]

theorem coupon_clip109 {y : ℝ} (hy : 0 ≤ y) :
    1/2*min 1 y ≤ 1-exp (-(9/10*y)) := by
  let z := min 1 y
  have hz : 0 ≤ z := le_min zero_le_one hy
  have hz' : z ≤ 1 := min_le_left _ _
  have h₁ : 1 ≤ (1-1/2*z)*(9/20*z+1)^2 := by
    linarith only [hz,mul_nonneg hz (sub_nonneg.mpr hz'),
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz')]
  have h₂ : (9/20*z+1)^2 ≤ exp (9/10*y) := by
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp (9/20*z)) 2).trans ?_
    rw [sq,←exp_add]
    exact exp_le_exp.mpr (by linarith only [show z ≤ y from min_le_right _ _])
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by linarith only [hz']))
  rw [exp_neg,inv_eq_one_div]
  exact le_sub_comm.mpr ((div_le_iff₀ (exp_pos _)).mpr h₃)

theorem coupon_full109 {y : ℝ} (hy : 10000 ≤ y) :
    999/1000 ≤ 1-exp (-(9/10*y)) := by
  rw [exp_neg,inv_eq_one_div]
  apply le_sub_comm.mpr
  rw [div_le_iff₀ (exp_pos _)]
  linarith only [hy,add_one_le_exp (9/10*y)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.coupon_rate109
#print axioms PaperB.Overlap107.coupon_price109
#print axioms PaperB.Overlap107.coupon_clip109
#print axioms PaperB.Overlap107.coupon_full109
