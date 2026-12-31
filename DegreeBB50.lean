module
public import RouteBB50

@[expose] public section

/-! Every graph induced on at most n/ℓ¹³ vertices has minimum degree below q/50. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace DegreeBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open CutsC50

variable (H : Range n d q ℓ)
include H

lemma square : 1000000*(d:ℝ) < (q:ℝ)^2 := by
  have hp := H.data.hℓ
  have hd := H.data.hd
  have he : 1000000*ℓ^2 < d := by
    linarith only [H.data.large,
      pow_lt_pow_right₀ (by linarith [H.data.hl] : 1 < ℓ) (by decide : 2 < 4)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg ℓ)
  linarith only [mul_lt_mul_of_pos_right he hd,pow_le_pow_left₀ hd.le H.order 2]

lemma background {a : ℝ} (ha : a ≤ (n:ℝ)/ℓ^13) :
    (d:ℝ)/n*a ≤ q/100 := by
  have hn := H.data.hn
  have hp := H.data.hℓ
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (d:ℝ)/n)).trans ?_
  field_simp
  have he : 100*ℓ ≤ ℓ^13 := by
    linarith only [mul_le_mul_of_nonneg_right H.data.hl hp.le,hp,
      pow_le_pow_right₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 2 ≤ 13)]
  linarith only [H.order,mul_le_mul_of_nonneg_right he H.hq.le]

omit H in
theorem vertex (H : Conditions G C d ℓ)
    (hs : (T.card:ℝ) ≤ Fintype.card V/ℓ^13) (hn : T.Nonempty) :
    ∃ x ∈ T, ((G.nb x ∩ T).card:ℝ) < (Fintype.card C:ℝ)/50 := by
  by_contra! hf
  have hp : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have he : (T.card:ℝ)*(Fintype.card C/50) ≤ edges G T T := by
    have hh := sum_le_sum hf
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh
  have hu : (Fintype.card C:ℝ)/100*T.card ≤
      edges G T T - (d:ℝ)/Fintype.card V*T.card*T.card := by
    linarith only [he,mul_le_mul_of_nonneg_right (background H.range hs) hp.le]
  have hv := (pow_le_pow_left₀ (by positivity) hu 2).trans (SpectralP50.pairing H.spec T T)
  linarith only [hv,mul_lt_mul_of_pos_right (square H.range) (pow_pos hp 2)]

end DegreeBB50
#print axioms DegreeBB50.vertex
