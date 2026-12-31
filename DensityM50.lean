module
public import TinyM50

@[expose] public section

/-! Numerical bounds on the bracket for the prescribed-set scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace DensityM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

open SparseM50

def fraction (d : ℕ) (ℓ : ℝ) := 1/((d:ℝ)*ℓ^13)

variable (H : Data n d ℓ)
include H

lemma logarithm : 1 ≤ log ℓ ∧ 102400*log ℓ ≤ ℓ := by
  have he : 1 ≤ log ℓ := (le_log_iff_exp_le H.hℓ).mpr (by linarith [H.hl,exp_one_lt_d9])
  exact ⟨he,by linarith only [ChooseD50.logarithm H.min,le_self_pow₀ he (by decide : 4 ≠ 0)]⟩

lemma exponent (hj : 2*ℓ ≤ (j:ℝ)*log ℓ) :
    exp 1 / fraction d ℓ * (1/ℓ)^j ≤ 1/2 := by
  have hp := H.hℓ
  have he : 1/ℓ = exp (-log ℓ) := by rw [exp_neg,exp_log hp,one_div]
  rw [fraction,one_div,div_inv_eq_mul,he,← exp_nat_mul,← H.log,
    show ℓ^13 = exp (13*log ℓ) by simpa [exp_log hp] using (exp_natCast_mul 13 (log ℓ)).symm]
  rw [← exp_add,← exp_add,← exp_add]
  have hu : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  refine le_trans (exp_le_exp.mpr ?_) hu
  linarith only [hj,H.hl,(logarithm H).1,(logarithm H).2]

lemma upper (hj : 2 ≤ j) :
    2*exp 1*d*fraction d ℓ/j ≤ 1/ℓ := by
  have hd := H.hd
  have hp := H.hℓ
  have hj' : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ : 0 < (j:ℝ) := by linarith
  unfold fraction
  field_simp
  have ht := le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 12 ≠ 0)
  linarith only [ht,H.hl,exp_one_lt_d9,mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ ℓ^12)]

lemma fit (hj : (j:ℝ) ≤ ℓ^2) : 4*(j:ℝ)*fraction d ℓ ≤ d := by
  have hd := H.hd
  have hp := H.hℓ
  unfold fraction
  field_simp
  have ht := pow_le_pow_right₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 2 ≤ 13)
  have he : 4 ≤ (d:ℝ)^2 := by nlinarith [H.high,H.hl]
  linarith only [ht,hj,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ℓ^13)]

theorem params (hj : 2*ℓ ≤ (j:ℝ)*log ℓ) (hm : (j:ℝ) ≤ ℓ^2) :
    Params d j (fraction d ℓ) := by
  have hp := H.hℓ
  have hd := H.hd
  have h : 2 ≤ j := by
    by_contra! hu
    have hh : (j:ℝ) < 2 := by exact_mod_cast hu
    linarith only [hj,(logarithm H).2,H.hℓ,
      mul_lt_mul_of_pos_right hh (by linarith [(logarithm H).1] : 0 < log ℓ)]
  refine ⟨by unfold fraction; positivity,h,fit H hm,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold fraction; positivity) (upper H h) j)
    (by unfold fraction; positivity)) (exponent H hj)

end DensityM50
#print axioms DensityM50.params
