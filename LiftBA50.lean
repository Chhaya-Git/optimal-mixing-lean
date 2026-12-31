module
public import PlanBA50

@[expose] public section

/-! Extend a plan backwards over a simultaneous deletion by selecting its seeds and the old blockers of later vertices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace LiftBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open PlanBA50
omit [Fintype V] [Fintype C]

variable (h : step G σ L W U R) (hr : r ≤ R) (P : Plan G σ L U X Y c r)
include h hr P

theorem extend :
    ∃ g, Plan G σ L W X (Y ∪ prefixSet G σ W U X Y c) g R := by
  let A := prefixSet G σ W U X Y c
  obtain ⟨f,hf⟩ := PlanBA50.split h
  let g := fun x => if x ∈ Y then c x else f x
  have sub : Y ∪ A ⊆ W := union_subset (P.sub.trans h.1) (inter_subset_left.trans sdiff_subset)
  have out : ∀ x ∈ A, x ∉ Y := fun x hx hy =>
    (mem_sdiff.mp (mem_inter.mp hx).1).2 (P.sub hy)
  have free : ∀ x ∈ A, ∀ y ∈ fan G σ x (g x), y ∉ W := by
    intro x hx
    rw [show g x = f x from ite_eq_right (out x hx)]
    exact (hf x (mem_inter.mp hx).1).2
  refine ⟨g,?_,sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hw⟩ := mem_inter.mp hx
    by_cases hu : x ∈ U
    · exact mem_union_left _ (P.seed (mem_inter.mpr ⟨hx,hu⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hw,hu⟩,mem_union_left _ hx⟩)
  · intro x hx
    rcases mem_union.mp hx with hy|ha
    · rw [show g x = c x from ite_eq_left hy]
      obtain ⟨hc,hd,he⟩ := P.good x hy
      exact ⟨hc,hd,he.trans hr⟩
    rw [show g x = f x from ite_eq_right (out x ha)]
    exact (hf x (mem_inter.mp ha).1).1
  · intro x hx z hz hw
    rcases mem_union.mp hx with hy|ha
    · rw [show g x = c x from ite_eq_left hy] at hz
      by_cases hu : z ∈ U
      · exact mem_union_left _ (P.closed x hy z hz hu)
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hw,hu⟩,
        mem_union_right _ (mem_biUnion.mpr ⟨x,hy,hz⟩)⟩)
    exact False.elim (free x ha z hz hw)
  intro T ht hn
  by_cases hT : T ⊆ Y
  · obtain ⟨x,hx,hv⟩ := P.first T hT hn
    refine ⟨x,hx,?_⟩
    rw [show g x = c x from ite_eq_left (hT hx)]
    exact hv
  obtain ⟨x,hx,hy⟩ := not_subset.mp hT
  have ha := (mem_union.mp (ht hx)).resolve_left hy
  exact ⟨x,hx,fun y he hu => free x ha y he (sub (ht hu))⟩

end LiftBA50
#print axioms LiftBA50.extend
