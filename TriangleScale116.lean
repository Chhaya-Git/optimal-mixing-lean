module
public import TriangleTheta116

@[expose] public section

/-! Move from the parameter's own denominator q-2 to the scale q².
The error in this scale is at most 600ℓ³/q. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {ℓ r : ℝ}

namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem triangle_small116 : 10^11 * ℓ^3 ≤ (q:ℝ) := by
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h := log_le_sub_one_of_pos (show 0 < ℓ/100 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [←log_le_log_iff (by positivity) H.qp,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [h,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

theorem theta_scaled116 :
    |(q:ℝ)^2 * (-theta116 d (q-1)) - (q:ℝ)*exp (-r)| ≤ 600*ℓ^3/q := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h₁ : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  let t := -theta116 d (q-1)
  have ht : 0 < t := neg_pos.mpr (theta_neg116 (by omega) (by omega))
  have he := exp_pos (-r)
  have hg : |((q:ℝ)-2)*t - exp (-r)| ≤ 120*ℓ^2/q * exp (-r) := by
    have h := mul_le_mul_of_nonneg_right H.theta_band116 he.le
    rw [←abs_of_pos he] at h
    change |((q:ℝ)-2)*t/|exp (-r)| - 1| * |exp (-r)| ≤ _ at h
    rw [←abs_mul,abs_of_pos he,sub_mul,div_mul_cancel₀ _ he.ne',one_mul] at h
    exact h
  have hu : 120*ℓ^2/q ≤ 1/10 := by
    linarith only [H.theta116_small.2,show 120*ℓ^2/q = (10/3)*(36*ℓ^2/q) by ring]
  have hs : (q:ℝ)*t ≤ 3*exp (-r) := by
    linarith only [he,(abs_le.mp hg).2,mul_le_mul_of_nonneg_right hu he.le,
      mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ q by linarith only [H.many]) ht.le]
  have hb := H.upper
  have h₀ : exp (-r) ≤ 4*ℓ/q := (le_div_iff₀ hq).mpr (by linarith only [hb])
  have hx : (q:ℝ)*|((q:ℝ)-2)*t-exp (-r)| ≤ 480*ℓ^3/q := by
    refine (mul_le_mul_of_nonneg_left (hg.trans
      (mul_le_mul_of_nonneg_left h₀ (by positivity))) hq.le).trans_eq ?_
    field_simp
    ring
  have hy : 2*(q:ℝ)*t ≤ 24*ℓ^3/q := by
    have h : 4*ℓ/q ≤ 4*ℓ^3/q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ H.lp (by decide : (3:ℕ) ≠ 0)) (by norm_num)) hq.le
    linarith only [hs,h₀,h,show 24*ℓ^3/q = 6*(4*ℓ^3/q) by ring]
  change |(q:ℝ)^2*t-(q:ℝ)*exp (-r)| ≤ _
  rw [show (q:ℝ)^2*t-(q:ℝ)*exp (-r) =
    q*(((q:ℝ)-2)*t-exp (-r)) + 2*q*t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hq,abs_of_pos (show 0 < 2*(q:ℝ)*t by positivity)]
  exact (add_le_add hx hy).trans (by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [show 0 < ℓ^3 by positivity]) hq.le)

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.triangle_small116
#print axioms PaperB.Overlap107.Scale.theta_scaled116
