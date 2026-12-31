module
public import ThresholdK50

@[expose] public section

/-! The first application can start from any fixed positive
fraction of long lists, provided the degree is sufficiently large. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace FixedK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

open ThresholdK50

lemma loss : 2*first s c ≤ s*ratio q ℓ := by
  have hf := D.first
  have hp : 0 < first s c := by linarith [D.threshold]
  apply le_of_mul_le_mul_right _ hp
  have h₁ := pow_le_pow_left₀ hp.le (D.firstL.trans D.Llog) 2
  have h₂ : 1 ≤ s*first s c := by
    rw [first,mul_div_cancel₀ _ D.pos.ne']
    linarith [D.threshold]
  linarith only [h₁,D.square,sq_nonneg (log ℓ),D.lower,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ratio q ℓ by linarith [D.high])]

lemma volume :
    p₀*n+M+1 ≤ (1-s)*(1-s)*(1-exp ℓ/n)*n := by
  have hs := D.pos
  have hu : s ≤ 1 := by linarith [D.margin,D.nonnegative]
  have hp := (DensityK50.density D).trans (DensityK50.slack D)
  have he := mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1)
    (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu))
  have ht : p₀+s ≤ (1-s)*(1-s)*(1-exp ℓ/n) := by
    linarith only [D.margin,he,mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hu),sq_nonneg s]
  have hx := (DensityK50.pins D).trans
    (mul_le_mul_of_nonneg_right (DensityK50.slack D) D.hn.le)
  linarith only [hx,mul_le_mul_of_nonneg_right ht D.hn.le]

lemma target : 8*(2*(level s c ℓ:ℝ)+5)*exp (2+c+(1-s)*first s c) ≤ ℓ := by
  have ht : 2 ≤ (level s c ℓ:ℝ) := by exact_mod_cast two D
  have he := mul_le_mul_of_nonneg_right (initial (c:=c) D.pos) (Nat.cast_nonneg (α:=ℝ) (level s c ℓ))
  linarith only [he,high D,mul_le_mul_of_nonneg_right ht
    (exp_pos (2+c+(1-s)*first s c)).le,exp_pos (2+c+(1-s)*first s c)]

theorem fixed :
    ScheduleR50.rule n q k₀ (exp ℓ) (p₀*n+M+1) (1/500) (2*level s c ℓ+5) := by
  have hs : s < 1 := by linarith [D.margin,D.nonnegative]
  refine RuleK50.rule D ((two D).trans (order D)) D.initial (by linarith [D.threshold])
    D.pos.le hs (sub_nonneg.mpr hs.le) (sub_le_self _ D.pos.le)
    (by linarith [D.first,D.threshold]) (loss D) (volume D) ?_ (by positivity) (target D) ?_
  · have h := le_self_pow₀ (by linarith [D.min] : 1 ≤ ℓ) (by decide : 10 ≠ 0)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [D.min])
  have he := low D
  unfold L at he
  linarith only [he,exp_pos (first s c)]

end FixedK50
#print axioms FixedK50.fixed
