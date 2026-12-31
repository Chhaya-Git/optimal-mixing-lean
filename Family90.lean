module
public import Entropy90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real EnsembleY50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

/-- Once the prescribed colouring estimates pay for the coloured
vertices and the two flags below, a single exponential error remains.
The choice of Y has already been handled by truncated_profile. -/
theorem data_union (d : ℕ) (blank : α) (r : ℝ) (hp : 2 ≤ Fintype.card α)
    (P : Network V → Prop) (A : (V → α) → Finset V → Network V → Prop)
    (cover : ∀ G, P G → ∃ c F, A c F G)
    {T : ℝ} (ht : 0 ≤ T)
    (bound : ∀ c F, uniform d (A c F) ≤
      T * dataWeight blank r c * exp (-r * F.card)) :
    uniform d P ≤ T * exp (2*Fintype.card V*exp (-r)) := by
  have hc : ∀ G, P G → ∃ c ∈ (univ : Finset (V → α)), ∃ F, A c F G := by
    intro G h
    obtain ⟨c,F,hf⟩ := cover G h
    exact ⟨c,mem_univ _,F,hf⟩
  have he : (∑ c : V → α, dataWeight blank r c) ≤ exp (Fintype.card V * exp (-r)) := by
    rw [weight_total V blank r hp, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  have hw (c : V → α) : 0 ≤ dataWeight blank r c := by
    have hx : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hp
    have hi : 0 < (Fintype.card α:ℝ)-1 := by linarith
    unfold dataWeight
    positivity
  apply (UnionH50.union d univ (fun c G => ∃ F, A c F G) hc).trans
  calc
    _ ≤ ∑ c : V → α, T * dataWeight blank r c * exp (Fintype.card V * exp (-r)) := by
      apply sum_le_sum
      intro c _
      have h : ∀ G, (∃ F, A c F G) → ∃ F ∈ (univ : Finset (Finset V)), A c F G := by simp
      refine (UnionH50.union d univ (A c) h).trans ?_
      refine (sum_le_sum (fun F _ => bound c F)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (UnionH50.subsets V r) (mul_nonneg ht (hw c))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) (exp_pos _).le).trans
      rw [mul_assoc, ← exp_add, ← two_mul, ← mul_assoc]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.data_union
