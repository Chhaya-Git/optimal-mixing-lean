module
public import HypBA50

@[expose] public section

/-! The first two simultaneous deletion rounds use the active-palette estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace EarlyBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50

def remaining (G : Network V) (σ : V → C) (B : Finset C) (ℓ : ℝ) (W : Finset V) :=
  W ∩ poor G W σ B ℓ

omit [Fintype V] [Fintype C] in
lemma avoids (ha : A ⊆ legal G W σ B x) :
    ∀ y ∈ fan G σ x A, y ∉ W :=
  fun y hy hw => (PartialZ50.mem.mp (ha (edge.mp hy).2)).2 y (edge.mp hy).1 hw rfl

variable (P : Problem G S σ B L d ℓ)
include P

lemma round (hs : W ⊆ S) :
    PlanBA50.step G σ L W (remaining G σ B ℓ W) d := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hx
  have hc : threshold ℓ ≤ (legal G W σ B x).card := by
    by_contra! he
    exact hn (mem_inter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,he.le⟩⟩)
  refine ⟨legal G W σ B x ∩ L x,⟨inter_subset_right,P.candidate (hs hw) sdiff_subset hc,?_⟩,
    avoids inter_subset_left⟩
  exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans (P.degree x).le)

lemma first : ((remaining G σ B ℓ S).card:ℝ) ≤ 99/100*Fintype.card V := by
  refine (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
    ((P.test (Subset.refl S)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  unfold maxPoor
  split
  · have hp := P.range.data.hℓ
    unfold tiny
    field_simp
    linarith [P.range.data.hl,le_self_pow₀ (by linarith [P.range.data.hl] : 1 ≤ ℓ)
      (by decide : 10 ≠ 0)]
  exact le_rfl

theorem second :
    ((remaining G σ B ℓ (remaining G σ B ℓ S)).card:ℝ) ≤ tiny ℓ*Fintype.card V := by
  have hs : remaining G σ B ℓ S ⊆ S := inter_subset_left
  have ht := P.test hs
  rw [maxPoor,ite_eq_left (first P)] at ht
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ht

end EarlyBA50
#print axioms EarlyBA50.second
