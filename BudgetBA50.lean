module
public import IterateBA50

@[expose] public section

/-! Ten contractions suffice. Two earlier rounds and all later dependencies still fit the three-degeneracy scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace BudgetBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open DecayBA50

variable (H : Data n d ℓ)
include H

lemma large : 400*ℓ ≤ (d:ℝ) := by
  linarith only [H.large,H.hl,le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ)
    (by decide : 4 ≠ 0)]

lemma tail {a : ℝ} (ha : a ≤ n) :
    (rate d ℓ)^10 * a ≤ (n:ℝ)/d^5 := by
  have hp := H.hℓ
  have hd := H.hd
  have hn := H.hn
  have he : 40000*ℓ^2 ≤ ℓ^4 := by
    linarith only [mul_le_mul_of_nonneg_right
      (show 40000 ≤ ℓ^2 by nlinarith [H.hl]) (sq_nonneg ℓ)]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 40000*ℓ^2) he 10
  rw [← pow_mul,show (4:ℕ)*10=40 by decide] at hs
  have ht : 10^6 * ℓ^40 ≤ (d:ℝ) := H.log ▸ MarginU50.power H.min (by decide : 40 ≤ 100)
  have hu : (40000*ℓ^2)^10 ≤ (d:ℝ)^5 := by
    linarith only [hs,ht,hd,le_self_pow₀ (by linarith [H.hl,H.high] : 1 ≤ (d:ℝ))
      (by decide : 5 ≠ 0)]
  refine (mul_le_mul_of_nonneg_left ha (by unfold rate; positivity : 0 ≤ rate d ℓ ^10)).trans ?_
  unfold rate
  rw [div_pow]
  field_simp
  simpa only [mul_pow,← pow_mul,show (2:ℕ)*10=20 by decide] using hu

lemma size : (n:ℝ)/d^5 ≤ (n:ℝ)/d^3 :=
  div_le_div_of_nonneg_left H.hn.le (pow_pos H.hd _)
    (pow_le_pow_right₀ (by linarith [H.hl,H.high]) (by decide : 3 ≤ 5))

lemma factor : 2*((d:ℝ)+2)*(400*ℓ+2)^11 ≤ (d:ℝ)^2 := by
  have hp := H.hℓ
  have hd := H.hd
  have he : 400*ℓ+2 ≤ ℓ^2 := by nlinarith [H.hl]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 400*ℓ+2) he 11
  rw [← pow_mul,show (2:ℕ)*11=22 by decide] at hs
  have ht : 10^6 * ℓ^22 ≤ (d:ℝ) := H.log ▸ MarginU50.power H.min (by decide : 22 ≤ 100)
  have hu : 4*(400*ℓ+2)^11 ≤ d := by linarith only [hs,ht,hd]
  linarith only [mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_right (show 2 ≤ (d:ℝ) by linarith [H.hl,H.high])
      (by positivity : 0 ≤ (400*ℓ+2)^11)]

theorem bound {a x : ℝ} (ha : a ≤ n) (hx : x ≤ (n:ℝ)/d^5) :
    ((d:ℝ)+2)*((400*ℓ+2)*((400*ℓ+2)^10*((rate d ℓ)^10*a+x))) ≤ (n:ℝ)/d^3 := by
  have hp := H.hℓ
  have hd := H.hd
  have hn := H.hn
  have ht := add_le_add (tail H ha) hx
  have hs := mul_le_mul_of_nonneg_right (factor H) (by positivity : 0 ≤ (n:ℝ)/d^5)
  rw [show (d:ℝ)^2 * ((n:ℝ)/d^5) = (n:ℝ)/d^3 by field_simp] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ ((d:ℝ)+2)*(400*ℓ+2)^11)]

end BudgetBA50
#print axioms BudgetBA50.bound
