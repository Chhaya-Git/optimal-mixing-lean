module
public import Micro109
public import CouponPrice109

@[expose] public section

/-! Exact probability of skipping a given column, and the loss
budget for the other rows. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {j : Fin q}
namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem micro_small : sourceTheta q ≤ 1/10^12 ∧ r*sourceTheta q ≤ 1/10^12 := by
  have ht := H.source_bounds.1.le
  have h₁ : 1 ≤ ℓ^2 := by nlinarith only [H.lp]
  have h₂ : r ≤ ℓ^2 := by nlinarith only [H.lp,H.high]
  exact ⟨(le_mul_of_one_le_left ht h₁).trans H.micro109,
    (mul_le_mul_of_nonneg_right h₂ ht).trans H.micro109⟩

theorem skip109 (ht : Law t) (hj : |(q:ℝ)*lineCol t j-1| ≤ 50*sourceTheta q) :
    0 < survive t {j} ∧ exp (-r-1/10000) ≤ survive t {j} ^ d := by
  have hq := H.qp
  have hθ := H.source_bounds.1
  obtain ⟨hs,hs'⟩ := H.micro_small
  have hc : (q:ℝ)*lineCol t j ≤ 1 + 50*sourceTheta q :=
    by linarith only [(abs_le.mp hj).2]
  have hc' : lineCol t j ≤ 2*sourceTheta q := by
    have h := (div_le_iff₀ hq).mp H.theta109.1
    exact (mul_le_mul_iff_right₀ hq).mp (by linarith only [hc,h,hs])
  have hn : 0 ≤ lineCol t j := sum_nonneg fun _ _ => ht.nn _
  have hp : 0 < 1-lineCol t j := by linarith only [hc',hs]
  have h₀ := one_sub_inv_le_log_of_pos hp
  have h₁ : - (1+60*sourceTheta q) ≤ (q:ℝ)*(1-(1-lineCol t j)⁻¹) := by
    rw [mul_sub,mul_one,←div_eq_mul_inv,le_sub_comm,div_le_iff₀ hp]
    linarith only [hc,hc',mul_le_mul_of_nonneg_right hs hn,hs,hθ]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left h₀ hq.le)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r by linarith only [H.low])
  rw [survive,sum_singleton]
  refine ⟨hp,?_⟩
  rw [←log_le_log_iff (exp_pos _) (pow_pos hp _),log_exp,log_pow,H.eqn]
  linarith only [h₃,hs']

theorem loss109 : exp (-(r/200)) ≤ 1/2 ∧ 2*exp (-(r/200))*(2*r) ≤ 1/10000 := by
  have hr := H.coupon_rate109
  have hr' : 0 < r := by linarith only [hr]
  have h₁ : log 40000 ≤ 500 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 200 by norm_num)
    rw [show (40000:ℝ) = 200^2 by norm_num,log_pow]
    norm_num
    linarith
  have h₂ := log_le_sub_one_of_pos (show 0 < r/1000 by positivity)
  rw [log_div hr'.ne' (by norm_num)] at h₂
  have h : 40000*r ≤ exp (r/200) := by
    rw [←log_le_iff_le_exp (by positivity),log_mul (by norm_num) hr'.ne']
    linarith only [h₁,h₂,hr,log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)]
  rw [exp_neg]
  constructor
  · rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [h,hr]
  rw [mul_comm (2:ℝ),mul_assoc,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [h]

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.skip109
#print axioms PaperB.Overlap107.Scale.loss109

