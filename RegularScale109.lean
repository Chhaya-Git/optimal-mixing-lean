module
public import One109

@[expose] public section

/-! Scale and scalar estimates used for the retained-source marginals. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {q d : ℕ} {ℓ r : ℝ}

theorem Scale.theta109 (H : Scale d q ℓ r) :
    1/(q:ℝ) ≤ sourceTheta q ∧ 50 * sourceTheta q ≤ 1 ∧
      r * (50 * sourceTheta q) ≤ 1 := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have ht := H.source_bounds.1
  have hlog : log ℓ ≤ ℓ/1000 := by
    have h := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h
    linarith only [h,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  have hsmall : ℓ * (50 * sourceTheta q) ≤ 1 := by
    rw [← log_le_log_iff (by positivity) zero_lt_one, log_one,
      log_mul hℓ.ne' (by positivity),log_mul (by norm_num) ht.ne', sourceTheta, log_rpow hp]
    linarith only [hlog,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 50 by norm_num)]
  refine ⟨?_, (le_mul_of_one_le_left (by positivity) H.lp).trans hsmall,
    (mul_le_mul_of_nonneg_right H.high (by positivity)).trans hsmall⟩
  rw [one_div,←Real.rpow_neg_one,sourceTheta]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [H.many]) (by norm_num)

/-- Convert a squared discrepancy on square roots to one on normalized masses.
Here v is the mass removed from the row or column by the source. -/
theorem normal_scalar109 {Q t w u v z θ : ℝ}
    (hq : 0 < Q) (ht : 0 ≤ t) (hw : 0 ≤ w) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hz : 1/2 ≤ z) (hz' : z ≤ 1) (hz'' : 1-z ≤ 2*θ)
    (hu : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ θ)
    (hw' : Q*w*z = u-v) (hh : (√t - √w)^2 ≤ 4*(θ^2/Q)) :
    |Q*t-u| ≤ 50*θ := by
  have hn := mul_nonneg hq.le hw
  have hc : Q*w ≤ 2 := by
    linarith only [hw',hu,hv,mul_le_mul_of_nonneg_left hz hn]
  have hd : |Q*w-u| ≤ 4*θ := by
    apply abs_le.mpr
    constructor
    · linarith only [hθ,hw',hv',mul_le_mul_of_nonneg_left hz' hn]
    · linarith only [hw',hv,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hz'),hz'']
  have h₁ : (√(Q*t)-√(Q*w))^2 ≤ (2*θ)^2 := by
    rw [sqrt_mul hq.le,sqrt_mul hq.le,←mul_sub,mul_pow,sq_sqrt hq.le]
    refine (mul_le_mul_of_nonneg_left hh hq.le).trans_eq ?_
    field_simp
    ring
  have h₂ : |√(Q*t)-√(Q*w)| ≤ 2*θ := by
    have h := sqrt_le_sqrt h₁
    rwa [sqrt_sq_eq_abs,sqrt_sq (by positivity)] at h
  have h₃ : √(Q*w) ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hc]⟩)
  have h₄ : √(Q*t)+√(Q*w) ≤ 6 := by linarith only [(abs_le.mp h₂).2,h₃,hθ']
  have h₅ : |Q*t-Q*w| ≤ 2*θ*6 := by
    have he : (√(Q*t)-√(Q*w))*(√(Q*t)+√(Q*w)) = Q*t-Q*w := by
      rw [mul_comm,←sq_sub_sq,sq_sqrt (mul_nonneg hq.le ht),sq_sqrt hn]
    rw [←he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √(Q*t)+√(Q*w))]
    exact mul_le_mul h₂ h₄ (by positivity) (by positivity)
  linarith only [hθ,h₅,hd,abs_sub_le (Q*t) (Q*w) u]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.theta109
#print axioms PaperB.Overlap107.normal_scalar109
