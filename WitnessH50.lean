module
public import UnionH50

@[expose] public section

/-! Weighted union bounds for one or two witnessing sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace WitnessH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open UnionH50

variable {Q : Network V → Prop}

theorem single {P : Finset V → Prop} {f : Finset V → Network V → Prop}
    (h : ∀ G, Q G → ∃ A, P A ∧ f A G)
    (hp : ∀ A, P A → uniform d (f A) ≤ exp (t-x*A.card)) :
    uniform d Q ≤ exp (t+Fintype.card V*exp (-x)) := by
  let U := univ.filter P
  have hc : ∀ G, Q G → ∃ A ∈ U, f A G := by
    intro G hG
    obtain ⟨A,ha,he⟩ := h G hG
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩,he⟩
  refine (UnionH50.union d U f hc).trans ?_
  calc
    _ ≤ ∑ A ∈ U, exp (t-x*A.card) := sum_le_sum fun A ha => hp A (mem_filter.mp ha).2
    _ ≤ ∑ A : Finset V, exp (t-x*A.card) :=
      sum_le_univ_sum_of_nonneg fun _ => (exp_pos _).le
    _ ≤ _ := by
      simp_rw [sub_eq_add_neg,← neg_mul,exp_add,← mul_sum]
      exact mul_le_mul_of_nonneg_left (subsets V x) (exp_pos _).le

theorem pair {P : Finset V → Finset V → Prop} {f : Finset V → Finset V → Network V → Prop}
    (h : ∀ G, Q G → ∃ A B, P A B ∧ f A B G)
    (hp : ∀ A B, P A B → uniform d (f A B) ≤ exp (t-x*A.card-y*B.card)) :
    uniform d Q ≤ exp (t+Fintype.card V*exp (-x)+Fintype.card V*exp (-y)) := by
  let U := (univ ×ˢ univ).filter fun e => P e.1 e.2
  have hc : ∀ G, Q G → ∃ e ∈ U, f e.1 e.2 G := by
    intro G hG
    obtain ⟨A,B,ha,he⟩ := h G hG
    exact ⟨(A,B),mem_filter.mpr ⟨by simp,ha⟩,he⟩
  refine (UnionH50.union d U (fun e => f e.1 e.2) hc).trans ?_
  calc
    _ ≤ ∑ e ∈ U, exp (t-x*e.1.card-y*e.2.card) :=
      sum_le_sum fun e he => hp e.1 e.2 (mem_filter.mp he).2
    _ ≤ ∑ e ∈ (univ ×ˢ univ : Finset (Finset V × Finset V)), exp (t-x*e.1.card-y*e.2.card) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := by
      rw [sum_product]
      simp only [sub_eq_add_neg,← neg_mul,exp_add,← mul_sum,← sum_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (subsets V x) (exp_pos _).le) (subsets V y)
        (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)

end WitnessH50
#print axioms WitnessH50.single
#print axioms WitnessH50.pair
