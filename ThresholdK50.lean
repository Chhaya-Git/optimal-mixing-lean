module
public import RuleK50

@[expose] public section

/-! The integer grid threshold and the last dyadic level. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace ThresholdK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

omit D in
lemma low (_h : Off n q M k₀ p₀ ℓ s c) : ℓ ≤ (level s c ℓ:ℝ)*L s c :=
  (div_le_iff₀ (Lpos s c)).mp (Nat.le_ceil _)

lemma high : (level s c ℓ:ℝ)*L s c ≤ 2*ℓ := by
  have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (div_nonneg D.positive.le (Lpos s c).le)) (Lpos s c)
  rw [add_mul,div_mul_cancel₀ _ (Lpos s c).ne'] at he
  unfold level
  linarith [D.Llog,D.log_small,D.log]

lemma two : 2 ≤ level s c ℓ := by
  have h : (2:ℝ) ≤ level s c ℓ := by
    apply le_of_mul_le_mul_right _ (Lpos s c)
    linarith [D.log_small,D.log,D.Llog,low D]
  exact_mod_cast h

lemma order : level s c ℓ ≤ k₀ := by
  have hc : 0 < c := by linarith [D.threshold]
  have he := D.lower.trans D.initial
  rw [level,Nat.ceil_le]
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_div_assoc,div_le_iff₀ (Lpos s c)]
  have hl : 2*c ≤ L s c := by linarith [D.first,D.firstL]
  linarith only [mul_le_mul_of_nonneg_left hl
    (mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) k₀)),mul_le_mul_of_nonneg_left he hc.le,
    sq_nonneg c]

lemma limit : ratio q ℓ ≤ (2*L s c)*((level s c ℓ:ℝ)-1) := by
  linarith [D.upper,low D,D.Llog,D.log_small,D.log]

lemma choose : ∃ N, GridD50.params ℓ (B s c) (level s c ℓ) N ∧ (r N)^2 ≤ 4*ℓ := by
  apply ChooseD50.choose D.min (by linarith [L_le s c,D.firstL,D.first,D.threshold]) D.large
  rw [← mul_div_assoc,le_div_iff₀ D.positive]
  simpa only [one_mul] using (low D).trans
    (mul_le_mul_of_nonneg_left (L_le s c) (Nat.cast_nonneg (α:=ℝ) (level s c ℓ)))

lemma floor : 320*log ℓ ≤ 2*(level s c ℓ:ℝ) := by
  apply le_of_mul_le_mul_right _ (Lpos s c)
  have hu := mul_le_mul_of_nonneg_left D.Llog (by linarith [D.log] : 0 ≤ log ℓ)
  linarith only [hu,D.square,low D,sq_nonneg (log ℓ)]

end ThresholdK50
#print axioms ThresholdK50.order
#print axioms ThresholdK50.choose
#print axioms ThresholdK50.floor
