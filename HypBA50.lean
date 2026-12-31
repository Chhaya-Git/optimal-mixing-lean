module
public import CostBA50

@[expose] public section

/-! Graph and list assumptions for a batch of changes. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace HypBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open PlanBA50 SparseM50

structure Conditions (G : Network V) (C : Type*) [Fintype C] (d : ℕ) (ℓ : ℝ) : Prop where
  range : Range (Fintype.card V) d (Fintype.card C) ℓ
  degree : ∀ x, (G.nb x).card = d
  spec : Centred45.residual G d
  thin : small 4 (1/(d:ℝ)^3) G
  active : Active G C ℓ

structure Problem (G : Network V) (S : Finset V) (σ : V → C) (B : Finset C)
    (L : V → Finset C) (d : ℕ) (ℓ : ℝ) : Prop extends Conditions G C d ℓ where
  proper : PartialZ50.proper G S σ
  color : ∀ x ∈ S, σ x ∈ B
  size : shrink (Fintype.card V) (Fintype.card C) S.card B.card
  bans : ∀ x ∈ S, (B \ L x).card + 4 ≤ threshold ℓ

lemma sub_card (H : Range n d q ℓ) : (threshold ℓ:ℝ) ≤ ℓ :=
  (Nat.floor_le (by have := H.data.hℓ; positivity : 0 ≤ ℓ/1000)).trans (by linarith [H.data.hl])

namespace Problem
variable (P : Problem G S σ B L d ℓ)
include P

lemma palette : (Fintype.card C:ℝ)/5 ≤ B.card :=
  WindowZ50.colors P.range (Nat.cast_nonneg S.card) P.size

lemma large : 200*ℓ ≤ (B.card:ℝ) := by linarith only [palette P,P.range.large]

lemma monotone (hs : W ⊆ S) : shrink (Fintype.card V) (Fintype.card C) W.card B.card := by
  unfold shrink
  refine le_trans ?_ P.size
  gcongr

lemma test (hs : W ⊆ S) :
    ((poor G W σ B ℓ).card:ℝ) ≤ maxPoor (Fintype.card V) W.card ℓ * Fintype.card V :=
  P.active W σ B (fun x hx y hy hw => P.proper x (hs hx) y hy (hs hw))
    (fun x hx => P.color x (hs hx)) (P.monotone hs)

lemma candidate (hx : x ∈ S) (hs : A ⊆ B) (hh : threshold ℓ ≤ A.card) :
    4 ≤ (A ∩ L x).card := by
  have hu : A ⊆ (A ∩ L x) ∪ (B \ L x) := by
    intro i hi
    by_cases he : i ∈ L x
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hs hi,he⟩)
  have h := (card_le_card hu).trans (card_union_le _ _)
  have ht := P.bans x hx
  omega

end Problem
end HypBA50
#print axioms HypBA50.Problem.candidate
