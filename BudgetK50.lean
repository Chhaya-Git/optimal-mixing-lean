module
public import DensityK50

@[expose] public section

/-! The logarithmic budget at a general exposure scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace BudgetK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

open ScaleR50 DensityK50

lemma exterior (hm : 2 ≤ m) (hx : ratio q ℓ ≤ x*((m:ℝ)-1)) :
    (m:ℝ)/(m-1) * (exp ℓ + (q:ℝ)/10) ≤ exp ℓ + (1+x)*q := by
  have h₁ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht := mul_le_mul_of_nonneg_right hx D.hq.le
  rw [D.ratio_eq] at ht
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < m-1)]
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ D.hq.le,D.hq]

lemma correction (hr : rate (exp ℓ/n)*u ≤ exp ℓ) :
    (rate (exp ℓ/n)-exp ℓ/n)*u ≤ q := by
  let p := exp ℓ/n
  have h : rate p-p = p*rate p := by
    have hs : p < 1 := small D
    unfold rate
    field_simp [ne_of_gt (sub_pos.mpr hs)]
    ring
  have he : 1 ≤ (q:ℝ) := by exact_mod_cast D.colors
  change (rate p-p)*u ≤ _
  rw [h,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr (by unfold p; positivity)).trans ((light D).trans he)

lemma budget (hm : 2 ≤ m) (hx : ratio q ℓ ≤ x*((m:ℝ)-1))
    (ha : 0 ≤ A) (hR : 2*A+2 < R) (he : R = ratio q ℓ+(2+x+t*A))
    (hr : rate (exp ℓ/n)*u ≤ exp ℓ) (ht : rate (exp ℓ/n)*u ≤ t*(R-2*A-2)*q) :
    (m:ℝ)/(m-1) * (exp ℓ + (q:ℝ)/10) + (rate (exp ℓ/n)-exp ℓ/n)*u +
      A/(R-2*A-2)*(rate (exp ℓ/n)*u) ≤ R * q := by
  have hb : A/(R-2*A-2)*(rate (exp ℓ/n)*u) ≤ t*A*q := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < R-2*A-2)]
    linarith only [mul_le_mul_of_nonneg_left ht ha]
  have hc := congrArg (fun i => i*(q:ℝ)) he
  linarith only [hb,hc,correction D hr,exterior D hm hx,D.ratio_eq]

lemma target (h : 8*z*exp (2+x+t*A) ≤ ℓ) :
    4*z ≤ exp (-(ratio q ℓ + (2+x+t*A)))*q := by
  apply le_of_mul_le_mul_right _ (exp_pos (2+x+t*A))
  rw [mul_right_comm (exp _),← exp_add,show -(ratio q ℓ + (2+x+t*A))+(2+x+t*A) =
    -ratio q ℓ by ring]
  linarith only [h,palette D]

end BudgetK50
#print axioms BudgetK50.budget
#print axioms BudgetK50.target
