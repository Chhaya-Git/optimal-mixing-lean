module
public import ApplyD50

@[expose] public section

/-! The last level can be chosen with 2^N between √ℓ and 2√ℓ. -/
noncomputable section
open scoped Classical
open Finset Real ScalesD50 GridD50
namespace ChooseD50
set_option maxHeartbeats 1700000
variable {ℓ b : ℝ} {m : ℕ}

lemma logarithm (hl : 10^36 ≤ ℓ) : 102400 * (log ℓ)^4 ≤ ℓ := by
  have hp : 0 < ℓ := by linarith
  have h1 : 0 ≤ log ℓ := Real.log_nonneg (by linarith)
  have h2 := Real.pow_div_factorial_le_exp (log ℓ) h1 8
  rw [Real.exp_log hp] at h2
  norm_num [Nat.factorial] at h2
  have h3 : (102400 * (log ℓ)^4)^2 ≤ ℓ^2 := by
    linarith only [h2,mul_le_mul_of_nonneg_left hl hp.le,hp]
  exact le_of_sq_le_sq h3 hp.le

lemma admissible (hl : 10^36 ≤ ℓ) (hb : 1 ≤ b) (hu : b ≤ log ℓ)
    (hm : 1 ≤ (m:ℝ) * (b/ℓ)) {N : ℕ} (h : ℓ ≤ (r N)^2) (h' : (r N)^2 ≤ 4*ℓ) :
    params ℓ b m N := by
  have hp : 0 < ℓ := by linarith
  have h1 : 1 ≤ log ℓ := hb.trans hu
  have hr : 0 < r N := by linarith [one N]
  have h2 : 160 * (log ℓ)^2 * r N ≤ ℓ := by
    have ha := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (log ℓ)^4)
    have hc := mul_le_mul_of_nonneg_right (logarithm hl) hp.le
    exact le_of_sq_le_sq (by linarith only [ha,hc]) hp.le
  have h3 : 160 * log ℓ * (r N * b) ≤ ℓ := by
    linarith only [h2,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ log ℓ * r N)]
  have h4 : r N*b < ℓ := by
    linarith only [h3,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r N*b),hp]
  refine ⟨⟨hl,div_le_div_of_nonneg_right hb hp.le,h,?_⟩,hm,?_⟩
  · rw [price,← mul_div_assoc,div_lt_one hp]
    exact h4
  rw [price,← mul_div_assoc,le_div_iff₀ (by positivity),← mul_div_assoc,div_le_iff₀ hp]
  linarith only [h3]

theorem choose (hl : 10^36 ≤ ℓ) (hb : 1 ≤ b) (hu : b ≤ log ℓ)
    (hm : 1 ≤ (m:ℝ) * (b/ℓ)) :
    ∃ N : ℕ, params ℓ b m N ∧ (r N)^2 ≤ 4*ℓ := by
  obtain ⟨j,hj,hk⟩ := exists_nat_pow_near (by linarith : 1 ≤ ℓ) (by norm_num : (1:ℝ) < 4)
  have e : (r (j+1))^2 = 4^(j+1) := by
    rw [r,← pow_mul,mul_comm,pow_mul]; norm_num
  have h : (r (j+1))^2 ≤ 4*ℓ := by
    rw [e,pow_succ']
    exact mul_le_mul_of_nonneg_left hj (by norm_num)
  exact ⟨j+1,admissible hl hb hu hm (hk.le.trans_eq e.symm) h,h⟩

end ChooseD50
#print axioms ChooseD50.choose
