module
public import LawL50

@[expose] public section

/-! Combine both orientations of every unordered colour pair and handle the diagonal separately. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace BothL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open InternalZ50

lemma ordered (f : C → C → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ e ∈ GraphY50.all C, (f e.1 e.2 + f e.2 e.1)) + ∑ i, f i i := by
  let S := InternalZ50.ordered (univ:Finset C)
  have he : (∑ e ∈ S, f e.1 e.2) =
      ∑ e ∈ GraphY50.all C, (f e.1 e.2 + f e.2 e.1) := by
    unfold S
    rw [paired,← GraphY50.all,sum_union (DirectionsP50.disjoint (D:=GraphY50.all C) (Subset.refl _)),
      sum_image Prod.swap_injective.injOn,sum_add_distrib]
    rfl
  rw [← he,show S = InternalZ50.ordered univ by rfl,InternalZ50.ordered,sum_filter,sum_product,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ (fun j => f i j) (mem_univ i)]
  rw [← sum_filter,show univ.filter (fun j => (i,j).1 ≠ (i,j).2) = univ.erase i by ext; simp [ne_comm]]

lemma paired (f : C → C → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2*(∑ e ∈ GraphY50.all C, f e.1 e.2) + ∑ i, f i i := by
  rw [ordered f,mul_sum]
  exact congrArg (· + ∑ i, f i i) (sum_congr rfl fun e _ => by rw [hs e.2 e.1,two_mul])

lemma product (f : C → C → ℝ) (h : ∀ i, f i i = 1) :
    (∏ e ∈ GraphY50.all C, (f e.1 e.2 * f e.2 e.1)) = ∏ i, ∏ j, f i j := by
  let S := InternalZ50.ordered (univ:Finset C)
  have he : (∏ e ∈ S, f e.1 e.2) =
      ∏ e ∈ GraphY50.all C, (f e.1 e.2 * f e.2 e.1) := by
    unfold S
    rw [InternalZ50.paired,← GraphY50.all,prod_union (DirectionsP50.disjoint (D:=GraphY50.all C) (Subset.refl _)),
      prod_image Prod.swap_injective.injOn,prod_mul_distrib]
    rfl
  rw [← he,show S = InternalZ50.ordered univ by rfl,InternalZ50.ordered,prod_filter,prod_product]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases he : i=j <;> simp [he,h]

end BothL50
#print axioms BothL50.paired
#print axioms BothL50.product
