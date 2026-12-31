module
public import One109

@[expose] public section

/-! A Chernoff bound at tilt θ/2 with mean (1-θ)d remains negligible
even after division by the row coverage probability. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {ℓ r : ℝ}

theorem tail_exponent109 {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1) (d : ℕ) :
    ((1-θ)*d)*(exp (θ/2) - 1) - θ/2*d ≤ -(θ^2*(d:ℝ)/4) := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(θ/2))) (exp_pos (θ/2)).le
  rw [←exp_add,neg_add_cancel,exp_zero] at h₁
  have h₂ : (1-θ)*(exp (θ/2)-1) - θ/2 ≤ -(θ^2/4) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-θ/2 by linarith only [ht'])
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'),pow_nonneg ht 3]
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) d)]

theorem Scale.tail_budget109 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ)) :
    (d:ℝ)^(1/4:ℝ) + ℓ ≤ (sourceTheta q)^2*d/4 := by
  have hd : 0 < (d:ℝ) := by linarith only [H.dp,H.qp]
  have ht := H.source_bounds.1
  have hl : 0 < ℓ := by linarith only [H.big]
  have h₁ : ℓ ≤ (d:ℝ)^(1/4:ℝ) := by
    rw [rpow_def_of_pos hd,←he,mul_one_div]
    refine le_trans ?_ (pow_div_factorial_le_exp (ℓ/4) (by positivity) 2)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right H.big hl.le,hl]
  have h₂ : ((d:ℝ)^(1/4:ℝ))^2 ≤ (sourceTheta q)^2*d := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hd,
      log_mul (by positivity) hd.ne',log_pow,sourceTheta,log_rpow H.qp,←he]
    push_cast
    linarith only [H.loghi,hl]
  have h₃ : 8 ≤ (d:ℝ)^(1/4:ℝ) := by linarith only [H.big,h₁]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (d:ℝ)^(1/4:ℝ) by positivity)]

theorem Scale.tail109 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ))
    (hs : 0 ≤ Draw84.rate d q) :
    exp (((1-sourceTheta q)*d)*(exp (sourceTheta q / 2) - 1) - sourceTheta q / 2 * d) /
      Draw84.p d (q-1) ≤ tinyTail d := by
  have hq := H.qp
  have hq' : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,hq])
  have hp : 0 < Draw84.p d (q-1) := Draw84.p_pos (by omega) (by omega)
  have hpos : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one hq).mpr (by linarith only [H.many]))
  have hlog := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ d/2 by positivity)
    (log_nonpos hpos.le (sub_le_self _ (by positivity)))
  obtain ⟨ht,ht',_⟩ := H.source_bounds
  unfold Draw84.rate at hs
  rw [tinyTail,← log_le_log_iff (by positivity) (exp_pos _), log_div (exp_pos _).ne' hp.ne',
    log_exp, log_exp]
  linarith only [hs,hlog,H.loghi,H.tail_budget109 he,tail_exponent109 ht.le ht' d]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tail_exponent109
#print axioms PaperB.Overlap107.Scale.tail_budget109
#print axioms PaperB.Overlap107.Scale.tail109
