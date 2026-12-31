module
public import EarlyBA50

@[expose] public section

/-! Four lightly used colours have few old blockers in the original colouring. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace FansBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50

def uses (G : Network V) (σ : V → C) (x : V) (i : C) : ℝ :=
  (((G.nb x).filter fun y => σ y = i).card:ℝ)
def frequent (G : Network V) (σ : V → C) (x : V) (ℓ : ℝ) :=
  univ.filter fun i => 100*ℓ < uses G σ x i

omit [Fintype V] [Fintype C] in
lemma fan_count (G : Network V) (σ : V → C) (x : V) (A : Finset C) :
    ∑ i ∈ A, uses G σ x i = ((fan G σ x A).card:ℝ) := by
  have hf : ∀ y ∈ fan G σ x A, σ y ∈ A := fun _ hy => (edge.mp hy).2
  have he (i : C) (hi : i ∈ A) :
      (fan G σ x A).filter (fun y => σ y = i) = (G.nb x).filter (fun y => σ y = i) := by
    ext y
    simp only [mem_filter,edge]
    grind
  have ht := sum_fiberwise_of_maps_to hf (fun _ => (1:ℝ))
  simpa only [uses,sum_const,nsmul_eq_mul,mul_one] using
    (sum_congr (s₁:=A) rfl (fun i hi => congrArg (fun v => ∑ _ ∈ v, (1:ℝ)) (he i hi).symm)).trans ht

omit [Fintype V] in
lemma four (ha : A.card = 4) (hs : ∀ i ∈ A, i ∉ frequent G σ x ℓ) :
    ((fan G σ x A).card:ℝ) ≤ 400*ℓ := by
  rw [← fan_count]
  have he : ∀ i ∈ A, uses G σ x i ≤ 100*ℓ :=
    fun i hi => le_of_not_gt fun h => hs i hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (sum_le_sum he).trans_eq (by rw [sum_const,nsmul_eq_mul,ha]; push_cast;ring)

lemma few (P : Problem G S σ B L d ℓ) (x : V) :
    ((frequent G σ x ℓ).card:ℝ) ≤ (Fintype.card C:ℝ)/100 := by
  let F := frequent G σ x ℓ
  have he : ∀ i ∈ F, 100*ℓ ≤ uses G σ x i := fun i hi => (mem_filter.mp hi).2.le
  have hu := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,fan_count] at hu
  have ht : ((fan G σ x F).card:ℝ) ≤ d :=
    Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans (P.degree x).le)
  apply le_of_mul_le_mul_right _ P.range.data.hℓ
  unfold F at *
  linarith only [hu,ht,P.range.order]

end FansBA50
#print axioms FansBA50.few
#print axioms FansBA50.four
