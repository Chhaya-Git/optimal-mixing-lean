module
public import HitsQ50

@[expose] public section

/-! The spectral estimate controls all source classes with unusually many neighbours in the active set. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace ScatterQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open HitsQ50 SourceQ50 OrdersA50

def slack (ℓ : ℝ) := 1/(1000*ℓ)
def allowance (ℓ : ℝ) := 1/ℓ^12

variable (H : Data n d ℓ)
include H

lemma budget : 100 ≤ allowance ℓ * (slack ℓ)^2 * d := by
  have hp := H.hℓ
  have hu : 10^6 * ℓ^15 ≤ (d:ℝ) := H.log ▸ MarginU50.power H.min (by decide : 15 ≤ 100)
  unfold slack allowance
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_right H.hl (pow_pos hp 14).le,pow_pos hp 14]

lemma scalar {e : ℝ} (ha : a ≤ n) (hb : 0 ≤ b)
    (ht : a ≤ (t-slack ℓ)*n) (he : t*(b*d) ≤ e)
    (hs : (e-(d:ℝ)/n*a*b)^2 ≤ 100*d*a*b) :
    b ≤ allowance ℓ*n := by
  have hp := H.hℓ
  have hn := H.hn
  have hd := H.hd
  have hu : 0 < slack ℓ := by unfold slack; positivity
  rcases hb.eq_or_lt with h|h
  · rw [← h]; unfold allowance; positivity
  have he' : slack ℓ * d*b ≤ e-(d:ℝ)/n*a*b := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (d:ℝ)*b),
      mul_le_mul_of_nonneg_right he hn.le]
  have hv : (slack ℓ*d*b)^2 ≤ 100*d*n*b := by
    refine ((pow_le_pow_left₀ (by positivity) he' 2).trans hs).trans ?_
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (slack ℓ*d)^2*b by positivity)
  linarith only [hv,mul_le_mul_of_nonneg_right (budget H)
    (by positivity : 0 ≤ (d:ℝ)*n*b)]

omit H in
theorem small (H : Data (Fintype.card V) d ℓ) (o : Ordered X d)
    (hs : Centred45.residual o.1.1 d)
    (ht : (inside σ B).card ≤ (t-slack ℓ)*Fintype.card V) :
    ((inside σ (excess (matrix σ (labels σ o)) B t)).card:ℝ) ≤ allowance ℓ * Fintype.card V :=
  scalar H (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _) ht
    (lower o σ B t) (SpectralP50.pairing hs _ _)

end ScatterQ50
#print axioms ScatterQ50.small
