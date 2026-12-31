module
public import RateF50

@[expose] public section

/-! Control the cost of the table histogram and the colouring choices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace BudgetF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}
open RangeF50 RateF50
variable (H : Range n d q ℓ)
include H

lemma log_count : log ((n:ℝ)*d+1) ≤ 4*√n := by
  have hp := H.data.hn
  have hh : (n:ℝ)+1 ≤ exp (2*√n) := by
    rw [two_mul,exp_add,← pow_two]
    have ht := pow_le_pow_left₀ (by positivity) (add_one_le_exp (√n)) 2
    refine le_trans ?_ ht
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (n:ℝ)]
  rw [Real.log_le_iff_le_exp (by positivity),show 4*√n=2*√n+2*√n by ring,exp_add,← pow_two]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh 2)
  nlinarith [H.data.order]

lemma hist : (q:ℝ)^2 * (1+2*log ((n:ℝ)*d+1)) ≤ n := by
  have hn := H.data.hn
  have hd := H.data.hd
  have h₁ : (d:ℝ)^3 ≤ √n :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact H.size)
  have h₂ : 1000 ≤ (d:ℝ) := H.data.hl.trans H.data.high
  have h₃ : 1 ≤ √n := Real.one_le_sqrt.mpr (by linarith [H.data.order])
  have h₄ : 9*(q:ℝ)^2 ≤ √n := by
    have hu : (q:ℝ) ≤ 2*d := by exact_mod_cast H.upper
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (d:ℝ)),
      pow_le_pow_left₀ H.hq.le hu 2,sq_nonneg (d:ℝ)]
  have h₅ : 1+2*log ((n:ℝ)*d+1) ≤ 9*√n := by linarith [log_count H]
  linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg n),Real.sq_sqrt hn.le]

lemma entropy : log q ≤ ℓ+1 := by
  have hd := H.data.hd
  have he : (q:ℝ) ≤ 2*d := by exact_mod_cast H.upper
  rw [log_le_iff_le_exp H.hq,exp_add,H.data.log]
  linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp 1) hd.le]

lemma margin :
    log q + log 2 + 8 - (d:ℝ)/(2*q) - (99/100)*rate d q (threshold ℓ) 10 ≤
      -(ℓ/50)-1 := by
  have hq := H.hq
  have he : (d:ℝ)/(2*q) = ((d:ℝ)/q)/2 := by ring
  rw [he]
  have h := rate_bound H
  have hu := H.excess
  unfold gap limit at h hu
  linarith only [h,hu,entropy H,H.log.2,H.data.hl,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cost : CostL50.cost n d q (threshold ℓ) 10 (99/100) ≤ -((n:ℝ)*ℓ/50) := by
  unfold CostL50.cost
  linarith only [hist H,mul_le_mul_of_nonneg_left (margin H) H.data.hn.le]

end BudgetF50
#print axioms BudgetF50.cost
