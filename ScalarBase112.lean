module
public import Move112

@[expose] public section

/-! Uniform numerical estimates for deleting marginal requirements.
The exponential tail estimate is stated for the combined mass of up to
eight lines. Only the single-line bound uses the lower bound on d. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000

namespace Scale
variable {q D d N : ℕ} {ℓ r p : ℝ} (H : Scale D q ℓ r)
include H

theorem tiny112 : ℓ*tol q ≤ 1/1000 ∧ 10^8*ℓ^2 ≤ tol q*q := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.big]
  have ht := H.tol_bounds.1
  have hlog : log ℓ ≤ ℓ/1000 := by
    have h := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h
    linarith only [h,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  constructor
  · rw [←log_le_log_iff (by positivity) (by norm_num),log_mul hℓ.ne' ht.ne',
      log_div (by norm_num) (by norm_num),log_one,tol,log_rpow hp]
    linarith only [H.loglo,H.big,hlog,log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul ht.ne' hp.ne',log_pow,log_pow,tol,log_rpow hp]
  push_cast
  linarith only [H.loglo,H.big,hlog,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

theorem good_mass112 (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    p ≤ 3/(q:ℝ) := by
  have ht := H.tol_bounds.2.1
  have hq := H.qp
  have hq' : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h : ((q:ℝ)-1)*p ≤ 2 := by linarith only [(abs_le.mp hg).2,ht]
  apply le_of_mul_le_mul_left _ hq'
  rw [←mul_div_assoc,le_div_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_right h hq.le,H.many]

theorem avoid112 (hd : d ≤ D) (hn : 128*ℓ ≤ (N:ℝ))
    (hp : 0 ≤ p) (h : p ≤ 24/(q:ℝ)) :
    1/2 ≤ 1-p ∧ exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2)) ≤ tol q/8 := by
  have hq := H.qp
  have hw : p ≤ 1/2 :=
    h.trans ((div_le_iff₀ hq).mpr (by linarith only [H.many]))
  have hd' : (d:ℝ) ≤ ℓ*q := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [H.eqn]
    exact mul_le_mul_of_nonneg_right H.high hq.le
  have hℓ : 0 < ℓ := by linarith only [H.big]
  have h₀ : (d:ℝ)*p ≤ 24*ℓ :=
    (mul_le_mul hd' h hp (by positivity)).trans_eq (by field_simp)
  have h₁ : 32*ℓ ≤ (N:ℝ)*((1-p)/2) := by
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) N),hn]
  refine ⟨by linarith only [hw],?_⟩
  have ht := H.tol_bounds.1
  rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_div ht.ne' (by norm_num),tol,log_rpow hq]
  linarith only [h₀,h₁,H.loghi,H.big,log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]

theorem chance_miss112 (hd' : D ≤ d+4) (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    (1-p)^d ≤ 8*ℓ/q := by
  have hq := H.qp
  have ht := H.tol_bounds.1
  have hw := H.good_mass112 hg
  have hp' : p ≤ 3*tol q := by
    have h := H.tol_bounds.2.2.2
    linarith only [hw,h,show 3/(q:ℝ) = 3*(1/(q:ℝ)) by ring]
  have h₀ : r - r*tol q ≤ (D:ℝ)*p := by
    rw [H.eqn]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hg).1 (show 0 ≤ r by linarith only [H.low]),
      mul_nonneg (show 0 ≤ r by linarith only [H.low]) hp]
  have h₁ : (D:ℝ) ≤ (d:ℝ)+4 := by exact_mod_cast hd'
  have h₂ : -1/2 ≤ (d:ℝ)*p-r := by
    linarith only [h₀,mul_le_mul_of_nonneg_right h₁ hp,hp',
      H.tiny112.1,mul_le_mul_of_nonneg_right H.high ht.le,mul_le_mul_of_nonneg_right H.lp ht.le]
  have h₃ : 1/2 ≤ exp ((d:ℝ)*p-r) := by
    linarith only [h₂,add_one_le_exp ((d:ℝ)*p-r)]
  have he : exp (-(d:ℝ)*p) ≤ 2*exp (-r) := by
    have h := mul_le_mul_of_nonneg_left h₃ (exp_pos (-(d:ℝ)*p)).le
    rw [←exp_add,show -(d:ℝ)*p+((d:ℝ)*p-r) = -r by ring] at h
    linarith only [h]
  calc
    _ ≤ exp (-(d:ℝ)*p) := by
      rw [neg_mul,←mul_neg,exp_nat_mul]
      have hp₁ : p ≤ 1 := hw.trans ((div_le_iff₀ hq).mpr (by linarith only [H.many]))
      exact pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by linarith only [add_one_le_exp (-p)]) d
    _ ≤ 2*exp (-r) := he
    _ ≤ _ := (le_div_iff₀ hq).mpr (by linarith only [H.upper])

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.tiny112
#print axioms PaperB.Overlap107.Scale.good_mass112
#print axioms PaperB.Overlap107.Scale.avoid112
#print axioms PaperB.Overlap107.Scale.chance_miss112
