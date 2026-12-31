module
public import ThetaSmall116

@[expose] public section

/-! A finite relative error for the negative repeat parameter.
The last-draw probability lies between exp(-r) and its multiple
1-3ℓ/q. This includes the shift from q to q-1 available colours. -/
noncomputable section
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1500000
variable {d q : ℕ} {ℓ r : ℝ}

namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem miss_band116 :
    (1-3*ℓ/q)*exp (-r) ≤ (1-1/((q:ℝ)-1))^(d-1) ∧
    (1-1/((q:ℝ)-1))^(d-1) ≤ exp (-r) := by
  have hq := H.qp
  have h₀ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h₁ : 0 < 1-1/((q:ℝ)-1) := sub_pos.mpr
    ((div_lt_one h₀).mpr (by linarith only [H.many]))
  have h₂ : 1-1/((q:ℝ)-1) ≤ 1 := sub_le_self _ (by positivity)
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith only [H.dp,H.many])
  constructor
  · apply le_of_mul_le_mul_left _ hq
    have hm := missing_lower (show (100:ℝ) ≤ q by linarith only [H.many]) H.low H.eqn
    have hx := pow_le_pow_of_le_one h₁.le h₂ (Nat.sub_le d 1)
    rw [←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hq.ne']
    refine le_trans ?_ (mul_le_mul (show (q:ℝ)-1 ≤ q by linarith) hx
      (pow_nonneg h₁.le _) hq.le)
    linarith only [hm,mul_le_mul_of_nonneg_right H.high (exp_pos (-r)).le]
  have he : 1-1/((q:ℝ)-1) ≤ exp (-(1/((q:ℝ)-1))) := by
    linarith only [Real.add_one_le_exp (-(1/((q:ℝ)-1)))]
  refine (pow_le_pow_left₀ h₁.le he (d-1)).trans ?_
  rw [←exp_nat_mul,Nat.cast_sub hd,Nat.cast_one,exp_le_exp,mul_neg,neg_le_neg_iff,
    ←mul_div_assoc,le_div_iff₀ h₀]
  linarith only [H.eqn,H.low]

theorem theta_band116 :
    |((q:ℝ)-2)*(-theta116 d (q-1))/exp (-r)-1| ≤ 120*ℓ^2/q := by
  have hq := H.qp
  have h₁ : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have h₂ : 0 < (q:ℝ)-2 := by linarith only [H.many]
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hQ : 2 ≤ q-1 := by omega
  have hk : q-1 ≤ d := by omega
  have hc := H.small_uniform112 hQ (Nat.sub_le q 1)
  have hu : 12*ℓ^2/q ≤ 1/20 := by
    linarith only [H.theta116_small.2,show 36*ℓ^2/q = 3*(12*ℓ^2/q) by ring]
  obtain ⟨hl,hr⟩ := theta_ratio116 hQ hk (hc.trans hu)
  have hv : p (d-1) (q-1-1)/p d (q-1) ≤ 1+120*ℓ^2/q := by
    linarith only [hr,hc,show 120*ℓ^2/q = 10*(12*ℓ^2/q) by ring]
  have he := theta_exact116 hQ hk
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,
    show (q:ℝ)-1-1 = (q:ℝ)-2 by ring] at he
  rw [he,←mul_assoc,mul_div_cancel₀ _ h₂.ne']
  have h₃ : 0 ≤ (1-1/((q:ℝ)-1))^(d-1) := by
    have h₀ : 0 < (q:ℝ)-1 := by linarith only [H.many]
    exact pow_nonneg (sub_nonneg.mpr ((div_le_one h₀).mpr (by linarith only [H.many]))) _
  have he' := exp_pos (-r)
  rw [abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [le_div_iff₀ he']
    refine le_trans ?_ (le_mul_of_one_le_right h₃ hl)
    refine le_trans ?_ H.miss_band116.1
    exact mul_le_mul_of_nonneg_right (by
      have h : 3*ℓ/q ≤ 120*ℓ^2/q := div_le_div_of_nonneg_right
        (by nlinarith only [H.lp]) hq.le
      linarith only [h]) he'.le
  rw [sub_le_iff_le_add,div_le_iff₀ he',add_comm,mul_comm _ (exp (-r))]
  exact mul_le_mul H.miss_band116.2 hv (by linarith only [hl]) he'.le

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.miss_band116
#print axioms PaperB.Overlap107.Scale.theta_band116
