module
public import BudgetK50

@[expose] public section

/-! A general sufficient condition for one exposure scale.
The parameter y covers the denominator loss in the tangent bound. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace RuleK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

open ScaleR50 DensityK50
variable {y : ℝ}

lemma volume (hf : u ≤ t*(1-y)*(1-exp ℓ/n)*n) :
    rate (exp ℓ/n)*u ≤ t*(1-y)*exp ℓ := by
  have h₁ := sub_pos.mpr (small D)
  have hp : 0 ≤ rate (exp ℓ/n) := div_nonneg (by positivity) h₁.le
  refine (mul_le_mul_of_nonneg_left hf hp).trans_eq ?_
  calc
    _ = t*(1-y)*(rate (exp ℓ/n)*(1-exp ℓ/n)*n) := by ring
    _ = _ := by rw [rate,div_mul_cancel₀ _ h₁.ne',div_mul_cancel₀ _ D.hn.ne']

theorem rule (hm : 2 ≤ m) (hx : ratio q ℓ ≤ x*((m:ℝ)-1)) (hx₀ : 0 ≤ x)
    (hy : 0 ≤ y) (hy' : y < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ A) (hA : 2*A ≤ y*ratio q ℓ)
    (hf : u ≤ t*(1-y)*(1-exp ℓ/n)*n)
    (hH : 1/ℓ^10 ≤ H) (hz : 0 ≤ z)
    (hs : 8*z*exp (2+x+t*A) ≤ ℓ) (he : 32*ℓ ≤ exp A*H*z) :
    ScheduleR50.rule n q m (exp ℓ) u H z := by
  let R := ratio q ℓ+(2+x+t*A)
  have hd : (1-y)*ratio q ℓ ≤ R-2*A-2 := by
    unfold R
    linarith only [hA,hx₀,mul_nonneg ht ha]
  have hR : 2*A+2 < R := by
    linarith only [hd,mul_pos (sub_pos.mpr hy') (show 0 < ratio q ℓ by linarith [D.high])]
  have hr := volume D hf
  have hr₁ : rate (exp ℓ/n)*u ≤ exp ℓ := hr.trans
    (mul_le_of_le_one_left (exp_pos _).le ((mul_le_of_le_one_right ht (sub_le_self _ hy)).trans ht'))
  have hr₂ : rate (exp ℓ/n)*u ≤ t*(R-2*A-2)*q := by
    refine hr.trans ?_
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd ht) D.hq.le
    linarith only [hi,congrArg (fun z => t*(1-y)*z) D.ratio_eq]
  refine ⟨A,R,⟨(exp_pos _).le,small D,D.colors,hm,spectral D hH,ha,hR,hz,
    BudgetK50.target D hs,BudgetK50.budget D hm hx ha hR rfl hr₁ hr₂⟩,?_⟩
  rwa [log_exp]

end RuleK50
#print axioms RuleK50.rule
