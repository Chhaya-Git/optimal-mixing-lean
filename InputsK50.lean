module
public import ConstantsK50

@[expose] public section

/-! An off-band positive-fraction input and the finite size
conditions used to set the exposure parameters. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace InputsK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50
open Frame45 (ratio)

structure Off (n q M k₀ : ℕ) (p₀ ℓ s c : ℝ) : Prop where
  min : 10^36 ≤ ℓ
  colors : 0 < q
  window : ratio q ℓ ≤ ℓ - 2*log ℓ + log 2
  lower : ℓ/2 ≤ ratio q ℓ
  size : exp ℓ ^ 6 ≤ n
  pins : ℓ * ((M:ℝ)+1) ≤ n
  nonnegative : 0 ≤ p₀
  pos : 0 < s
  margin : p₀+4*s ≤ 1
  threshold : 1 ≤ c
  initial : ratio q ℓ ≤ c*((k₀:ℝ)-1)
  palette : k₀ ≤ q
  large : B s c ≤ log ℓ

namespace Off
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

lemma positive : 0 < ℓ := by linarith [D.min]
lemma hq : 0 < (q:ℝ) := Nat.cast_pos.mpr D.colors
lemma hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) D.size
lemma first : 4*c+100 ≤ ConstantsK50.first s c :=
  ConstantsK50.threshold D.pos (by linarith [D.nonnegative,D.margin]) D.threshold
lemma firstL : ConstantsK50.first s c ≤ L s c :=
  first_le D.pos (by linarith [D.nonnegative,D.margin]) D.threshold
lemma Llog : L s c ≤ log ℓ := (L_le s c).trans D.large
lemma log : 100 ≤ Real.log ℓ := by linarith [D.Llog,D.firstL,D.first,D.threshold]
lemma square : 100000*(Real.log ℓ)^2 ≤ ℓ := by
  have h : (Real.log ℓ)^2 ≤ (Real.log ℓ)^4 :=
    pow_le_pow_right₀ (by linarith [D.log]) (by decide : 2 ≤ 4)
  linarith only [h,ChooseD50.logarithm D.min,sq_nonneg (Real.log ℓ)]
lemma log_small : 100000*Real.log ℓ ≤ ℓ := by
  have h := le_self_pow₀ (by linarith [D.log] : 1 ≤ Real.log ℓ) (by decide : 2 ≠ 0)
  linarith [D.square]
lemma upper : ratio q ℓ ≤ ℓ := by
  linarith [D.window,D.log,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
lemma high : 1 ≤ ratio q ℓ := by linarith [D.min,D.lower]
lemma d_large : 10^6 ≤ exp ℓ := by linarith [Real.add_one_le_exp ℓ,D.min]
lemma order : (q:ℝ) ≤ exp ℓ := by
  simpa using (le_div_iff₀ D.hq).mp D.high
lemma ratio_eq : ratio q ℓ * q = exp ℓ := div_mul_cancel₀ _ D.hq.ne'
lemma degree : exp ℓ ≤ ℓ*q := D.ratio_eq.symm.le.trans
  (mul_le_mul_of_nonneg_right D.upper D.hq.le)

end Off
end InputsK50
#print axioms InputsK50.Off.upper
#print axioms InputsK50.Off.degree
