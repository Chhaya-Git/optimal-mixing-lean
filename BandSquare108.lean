module
public import Band108

@[expose] public section

/-! Elementary growth bounds for the weighted covering error. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1000000

theorem square_budget {q : ℕ} {r ℓ : ℝ} (hq : (100:ℝ)^8 ≤ q) (hl : 10^36 ≤ ℓ)
    (hlog : ℓ/2 ≤ log (q:ℝ)) (hm : (q:ℝ)*exp (-r) ≤ 4*ℓ) :
    1000*ℓ ≤ √q ∧ exp (-r) * (q:ℝ)^(5/4:ℝ) ≤ (q:ℝ)/250 := by
  have hq' : 1 ≤ (q:ℝ) := by linarith only [hq]
  have hp : 0 < (q:ℝ) := by linarith only [hq']
  have hℓ : 0 < ℓ := by linarith only [hl]
  have h₁ : 1000*ℓ ≤ √q := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt hp.le,
      log_mul (by norm_num) hℓ.ne']
    have h := log_le_sub_one_of_pos (show 0 < ℓ/10 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h
    linarith only [hl,hlog,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]
  refine ⟨h₁,?_⟩
  have h₂ : (q:ℝ)^(5/4:ℝ) ≤ (q:ℝ)*√q := by
    rw [mul_comm (q:ℝ), Real.sqrt_eq_rpow,←rpow_add_one hp.ne']
    exact rpow_le_rpow_of_exponent_le hq' (by norm_num)
  refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans ?_
  rw [←mul_assoc, mul_comm (exp _)]
  linarith only [mul_le_mul_of_nonneg_right hm (sqrt_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (q:ℝ)),sq_sqrt hp.le]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.square_budget
