module
public import InputsK50

@[expose] public section

/-! Basic consequences of the palette window and size bound. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace DensityK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

lemma palette : ℓ/2 ≤ exp (-ratio q ℓ)*q := by
  have he : exp (-(ℓ-2*log ℓ+log 2)) = ℓ^2/(2*exp ℓ) := by
    rw [show -(ℓ-2*log ℓ+log 2) = (2:ℕ)*log ℓ-(log 2+ℓ) by push_cast; ring,
      exp_sub,exp_nat_mul,exp_log D.positive,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg D.window)) D.hq.le)
  rw [he]
  have hh := D.positive
  field_simp
  linarith [D.degree]

lemma squared : exp ℓ ^ 2 ≤ (n:ℝ) := by
  exact le_trans (pow_le_pow_right₀ (by linarith [D.d_large]) (by decide : 2 ≤ 6)) D.size

lemma light : exp ℓ / n * exp ℓ ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_one D.hn,← sq]
  exact squared D

lemma density : exp ℓ/n ≤ 1/ℓ := by
  have ht := mul_le_mul_of_nonneg_left (show ℓ ≤ exp ℓ by linarith [add_one_le_exp ℓ]) (exp_pos ℓ).le
  rw [div_le_div_iff₀ D.hn D.positive,one_mul]
  exact ht.trans (by rw [← sq]; exact squared D)

lemma small : exp ℓ / n < 1 :=
  (density D).trans_lt ((div_lt_one D.positive).mpr (by linarith [D.min]))

lemma spectral (h : 1/ℓ^10 ≤ H) : 20000*exp ℓ ≤ H*(q:ℝ)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have hl := D.positive
  have h₁ : 20000*ℓ^12 ≤ exp ℓ := by
    linarith only [MarginU50.power D.min (by decide : 12 ≤ 100),
      show 0 ≤ ℓ^12 by positivity]
  have h₂ := pow_le_pow_left₀ (exp_pos ℓ).le D.degree 2
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < ℓ^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos ℓ).le,h₂]

lemma slack : 1/ℓ ≤ s := by
  have h : first s c ≤ ℓ := by linarith [D.firstL,D.Llog,D.log_small,D.log]
  rw [first,div_le_iff₀ D.pos] at h
  rw [div_le_iff₀ D.positive]
  linarith [D.threshold]

lemma pins : (M:ℝ)+1 ≤ 1/ℓ*n := by
  have hp := D.positive
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith [D.pins]

end DensityK50
#print axioms DensityK50.palette
#print axioms DensityK50.spectral
#print axioms DensityK50.slack
