module
public import LiftBA50

@[expose] public section

/-! The size plus the seed budget grows by at most the old fan bound plus two per simultaneous deletion. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace CostBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open PlanBA50
omit [Fintype V] [Fintype C]

lemma prefix_bound (P : Plan G σ L U X Y c r) (W : Finset V) :
    ((prefixSet G σ W U X Y c).card:ℝ) ≤ X.card + (Y.card:ℝ)*r := by
  let f := fun y => fan G σ y (c y)
  have h : (prefixSet G σ W U X Y c).card ≤ X.card + ∑ y ∈ Y, (f y).card :=
    (card_le_card inter_subset_right).trans
      ((card_union_le X (Y.biUnion f)).trans (Nat.add_le_add_left card_biUnion_le _))
  have he := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_sum] at he
  refine he.trans (add_le_add_right ?_ _)
  exact (sum_le_sum fun y hy => (P.good y hy).2.2).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem extend (h : step G σ L W U R) (hr : r ≤ R) (hp : 0 ≤ r)
    (P : admits G σ L U X r M) :
    admits G σ L W X R ((r+2)*M) := by
  obtain ⟨Y,c,P,hc⟩ := P
  obtain ⟨g,hg⟩ := LiftBA50.extend h hr P
  refine ⟨_,g,hg,?_⟩
  have he : ((Y ∪ prefixSet G σ W U X Y c).card:ℝ) ≤
      Y.card + ((prefixSet G σ W U X Y c).card:ℝ) := by exact_mod_cast card_union_le _ _
  linarith only [he,prefix_bound P W,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ r+2),
    mul_nonneg hp (Nat.cast_nonneg X.card),Nat.cast_nonneg (α:=ℝ) Y.card]

end CostBA50
#print axioms CostBA50.extend
