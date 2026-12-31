module
public import SerialBA50

@[expose] public section

/-! One degree deletion contracts the surviving set by at least a factor d/(40000 ℓ²). -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace DecayBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 LateBA50

def rate (d : ℕ) (ℓ : ℝ) := 40000*ℓ^2/d

variable (H : Range n d q ℓ)
include H

lemma small : rate d ℓ ≤ 1 := by
  rw [rate,div_le_one H.data.hd]
  linarith only [H.data.large,pow_le_pow_right₀ (by linarith [H.data.hl] : 1 ≤ ℓ)
    (by decide : 2 ≤ 4),sq_nonneg ℓ]

lemma background {a : ℝ} (ha : a ≤ tiny ℓ*n) : (d:ℝ)/n*a ≤ q/20 := by
  have hn := H.data.hn
  have hp := H.data.hℓ
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (d:ℝ)/n)).trans ?_
  unfold tiny
  field_simp
  have hs : 20*ℓ ≤ ℓ^10 := by
    linarith [mul_le_mul_of_nonneg_right H.data.hl hp.le,
      pow_le_pow_right₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 2 ≤ 10)]
  linarith only [H.order,mul_le_mul_of_nonneg_right hs H.hq.le]

lemma decrease {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a ≤ tiny ℓ*n)
    (he : (q:ℝ)/10*b ≤ e) (hs : (e-(d:ℝ)/n*a*b)^2 ≤ 100*d*a*b) :
    b ≤ rate d ℓ*a := by
  have hp := H.data.hℓ
  have hd := H.data.hd
  have hq := H.hq
  rcases hb.eq_or_lt with h|h
  · rw [← h]; unfold rate; positivity
  have hf : (q:ℝ)/20*b ≤ e-(d:ℝ)/n*a*b := by
    linarith only [he,mul_le_mul_of_nonneg_right (background H ht) hb]
  have hu := (pow_le_pow_left₀ (by positivity) hf 2).trans hs
  have hr := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le H.order 2)
    (sq_nonneg b)
  unfold rate
  field_simp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)*b)
  linarith only [hr,mul_le_mul_of_nonneg_right hu (sq_nonneg ℓ)]

omit H in
theorem bound (H : Conditions G C d ℓ)
    (hs : (W.card:ℝ) ≤ tiny ℓ*Fintype.card V) :
    ((remain G (Fintype.card C) W).card:ℝ) ≤ rate d ℓ*W.card := by
  let T := remain G (Fintype.card C) W
  have he : ∀ x ∈ T, (Fintype.card C:ℝ)/10 ≤ CutsC50.count G W x :=
    fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le
  have ht := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_comm] at ht
  exact decrease H.range (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs ht (SpectralP50.pairing H.spec W T)

end DecayBA50
#print axioms DecayBA50.bound
