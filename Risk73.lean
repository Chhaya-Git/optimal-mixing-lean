module
public import Price72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Error73
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 PaperB.Network
variable {n d : ℕ} {ℓ x : ℝ}


namespace Price
variable (h : Data n d ℓ)
include h

lemma target : TargetBN50.error n d ℓ ≤ 100*(d:ℝ)^3/n := by
  have hd := h.hd
  have hn := h.hn
  have hl := h.hℓ
  have hu := (Allowance50.wide h.min).trans_eq h.log
  have hx : exp (-(4*(d:ℝ)^2)-BudgetBK50.rate n d ℓ/100) ≤
      exp (-(BudgetBK50.rate n d ℓ/100)) := exp_le_exp.mpr (by linarith only [sq_nonneg (d:ℝ)])
  refine le_trans hx ?_
  rw [exp_neg,inv_eq_one_div,le_div_iff₀ hn,div_mul_eq_mul_div,one_mul,div_le_iff₀ (exp_pos _)]
  have ht : (n:ℝ) ≤ 100*(d:ℝ)^3*(BudgetBK50.rate n d ℓ/100) := by
    unfold BudgetBK50.rate
    field_simp
    have hh := pow_le_pow_left₀ (by positivity) hu 2
    rw [←pow_mul] at hh
    exact hh
  linarith only [ht,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (BudgetBK50.rate n d ℓ/100))
    (show 0 ≤ 100*(d:ℝ)^3 by positivity),show 0 ≤ (d:ℝ)^3 by positivity]

lemma short : 2*(d:ℝ)*ℓ^13/n ≤ 2*(d:ℝ)^2/n := by
  apply div_le_div_of_nonneg_right _ h.hn.le
  linarith only [mul_le_mul_of_nonneg_left ((Allowance50.wide h.min).trans_eq h.log) h.hd.le]

lemma few : 2*d/((n:ℝ)*√ℓ) ≤ 2*d/(n:ℝ) := by
  have he : 1 ≤ √ℓ := by rw [Real.le_sqrt (by norm_num) h.hℓ.le];linarith only [h.hl]
  exact div_le_div_of_nonneg_left (by positivity) h.hn (le_mul_of_one_le_right h.hn.le he)
end Price

end Error73
