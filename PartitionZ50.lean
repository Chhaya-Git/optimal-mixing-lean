module
public import DampZ50

@[expose] public section

/-! A product inequality for arbitrary penalties on edges
inside T, and the corresponding exponential tail bound. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace PartitionZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open CompareZ50 ExchangeZ50 DampZ50

variable {f : V × V → ℝ} {F : Links V} {u : ℝ}

theorem product (hf : supported T f) (hF : F ⊆ keys T)
    (hn : 0 < Fintype.card V) (hd : 0 < d) :
    partition V d (mask F f) ≤
      exp (-rate (Fintype.card V) d T.card * ∑ e ∈ F, (1-f e)) * (regular V d).card := by
  induction F using Finset.induction_on with
  | empty => simp [partition,mask,weight]
  | @insert e F he ih =>
    obtain ⟨ht,hF⟩ := insert_subset_iff.mp hF
    refine (step hf he ht hn hd).trans ?_
    rw [sum_insert he,mul_add,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hF) (exp_pos _).le

theorem complete (hf : supported T f) (hn : 0 < Fintype.card V) (hd : 0 < d) :
    partition V d f ≤
      exp (-rate (Fintype.card V) d T.card * ∑ e ∈ keys T, (1-f e)) * (regular V d).card := by
  have h := product hf (Subset.refl _) hn hd
  have he : mask (keys T) f = f := by
    funext e
    by_cases ht : e ∈ keys T
    · simp [mask,ht]
    simp [mask,hf.2 e ht]
  rwa [he] at h

lemma transfer (Q : Network V → Prop) {g : V × V → ℝ} {t : ℝ}
    (hg : ∀ D : Links V, 0 ≤ weight g D)
    (h : ∀ D ∈ regular V d, Q (graphOf D) → exp (-u) ≤ weight g D)
    (hp : partition V d g ≤ exp t * (regular V d).card) :
    EnsembleY50.uniform d Q ≤ exp (u+t) := by
  rw [EnsembleY50.uniform,EnsembleY50.card,EnsembleY50.count]
  by_cases hr : (regular V d).card = 0
  · simp [hr,(exp_pos _).le]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(regular V d).card)).mpr
  have hu : (((regular V d).filter fun D => Q (graphOf D)).card:ℝ)*exp (-u) ≤
      partition V d g := by
    have ht := sum_le_sum (s:=(regular V d).filter (fun D => Q (graphOf D)))
      (f:=fun _ => exp (-u)) (g:=weight g) fun D hD =>
      h D (mem_filter.mp hD).1 (mem_filter.mp hD).2
    rw [sum_const,nsmul_eq_mul] at ht
    exact ht.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hg _))
  apply le_of_mul_le_mul_right _ (exp_pos (-u))
  rw [mul_right_comm (exp _),← exp_add,show u+t + -u=t by ring]
  exact hu.trans hp

theorem tail (hf : supported T f) (hF : F ⊆ keys T)
    (hn : 0 < Fintype.card V) (hd : 0 < d) (Q : Network V → Prop)
    (h : ∀ D ∈ regular V d, Q (graphOf D) → exp (-u) ≤ weight (mask F f) D) :
    EnsembleY50.uniform d Q ≤
      exp (u - rate (Fintype.card V) d T.card * ∑ e ∈ F, (1-f e)) := by
  rw [sub_eq_add_neg,← neg_mul]
  exact transfer Q (nonneg (masked hf F)) h (product hf hF hn hd)

end PartitionZ50
#print axioms PartitionZ50.product
#print axioms PartitionZ50.complete
#print axioms PartitionZ50.tail
