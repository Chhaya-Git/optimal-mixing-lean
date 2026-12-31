module
public import EqualOff108

@[expose] public section

/-! A numerical allowance of 1/1000 of the one-column coefficient suffices
for the sum of all pair corrections. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1800000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {ℓ r : ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Scale.coupon_small (H : Scale d q ℓ r) (hx : MassBound x) {h : ℝ} (hh : h ≤ 1/(q:ℝ)) :
    288*exp (-r)*((d:ℝ)*(4*(defects x/q)+3*h)) ≤ 1/1000 := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hpow : 1 ≤ (q:ℝ)^(9/10:ℝ) := one_le_rpow
    (by linarith only [H.many]) (by norm_num)
  have h₁ : 4*(defects x/q)+3*h ≤ 7*(q:ℝ)^(9/10:ℝ)/q := by
    unfold MassBound at hx
    linarith only [hh,div_le_div_of_nonneg_right hx hp.le,
      div_le_div_of_nonneg_right hpow hp.le,
      show 7*(q:ℝ)^(9/10:ℝ)/q = 7*((q:ℝ)^(9/10:ℝ)/q) by ring]
  have h₂ : (d:ℝ)*exp (-r) ≤ 4*ℓ^2 := by
    rw [H.eqn,mul_assoc]
    exact (mul_le_mul H.high H.upper (by positivity) hℓ.le).trans_eq (by ring)
  have hlog : log ℓ ≤ ℓ/1000 := by
    have hm := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at hm
    linarith only [hm,H.big,log_le_sub_one_of_pos (show (0:ℝ)<2000 by norm_num)]
  have h₃ : 8064000*ℓ^2*(q:ℝ)^(9/10:ℝ) ≤ q := by
    rw [← log_le_log_iff (by positivity) hp,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_rpow hp]
    push_cast
    linarith only [hlog,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ)<8064000 by norm_num)]
  have h := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (d:ℝ)*exp (-r) by positivity)
  have he := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 7*(q:ℝ)^(9/10:ℝ)/q by positivity)
  have hu := h.trans he
  have hb : 288*(4*ℓ^2*(7*(q:ℝ)^(9/10:ℝ)/q)) ≤ 1/1000 := by
    field_simp
    linarith only [h₃]
  linarith only [hu,hb]

theorem Profile.coupon_small (D : Profile x P) (H : Scale d q ℓ r) (hx : MassBound x)
    {a : Cell q} (ha : 0 < cell x a) (hh : hsrc x P a ≤ 1/(q:ℝ)) (i : Fin q) :
    288*(exp (-r)*couponSum d (tilted x P a) i) ≤ 1/1000 := by
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (D.coupon_bound (by linarith only [H.many]) ha i) (by positivity)).trans (H.coupon_small hx hh)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.coupon_small
#print axioms PaperB.Overlap107.Profile.coupon_small
