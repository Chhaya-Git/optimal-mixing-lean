module
public import AvoidZ50

@[expose] public section

/-! The internal pairs of a vertex set and the probability
that it is independent. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace InternalZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ExchangeZ50

def ordered (A : Finset V) := (A ×ˢ A).filter fun e => e.1 ≠ e.2

omit [Fintype V] in
lemma ordered_size (A : Finset V) : (ordered A).card = A.card*(A.card-1) := by
  rw [show (ordered A).card = ∑ _ ∈ ordered A, (1:ℕ) by simp,ordered,sum_filter,sum_product]
  refine (sum_congr (g:=fun _ => A.card-1) rfl ?_).trans (by simp)
  intro x hx
  have he : A.filter (fun y => (x,y).1 ≠ (x,y).2) = A.erase x :=
    by ext; simp [and_comm,ne_comm]
  rw [← sum_filter,he,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx]

variable {e : V × V}

lemma contains (h : e ∈ keys A) : e ∈ ordered A ∧ e = key e.1 e.2 := by
  have he := ends (EdgesT50.subset A h)
  have ht := EdgesT50.mem.mp (show key e.1 e.2 ∈ keys A by rwa [← he.1])
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht.1,ht.2.1⟩,ht.2.2⟩,he.1⟩

lemma paired (A : Finset V) : ordered A = keys A ∪ (keys A).image Prod.swap := by
  ext e
  rw [mem_union]
  constructor
  · rintro he
    have hu : key e.1 e.2 ∈ keys A := mem_image.mpr ⟨e,he,rfl⟩
    rcases form e.1 e.2 with ha|ha
    · rw [ha] at hu
      exact Or.inl hu
    exact Or.inr (mem_image.mpr ⟨_,hu,by rw [ha]; rfl⟩)
  rintro (he|he)
  · exact (contains he).1
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hn⟩ := mem_filter.mp (contains hf).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hi).2,(mem_product.mp hi).1⟩,hn.symm⟩

theorem size (A : Finset V) : 2*(keys A).card = A.card*(A.card-1) := by
  have hd : Disjoint (keys A) ((keys A).image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro e he hm
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
    have h : f.swap = f :=
      (contains he).2.trans ((EdgesT50.sym _ _).trans (contains hf).2.symm)
    exact (mem_filter.mp (contains hf).1).2 (congrArg Prod.snd h)
  rw [← ordered_size,paired,card_union_of_disjoint hd,
    card_image_of_injective _ Prod.swap_injective,two_mul]

theorem indep (A : Finset V) (hn : 0 < Fintype.card V) (hd : 0 < d) :
    EnsembleY50.uniform d (fun G => Independent44.Indep G A) ≤
      exp (-rate (Fintype.card V) d A.card * (keys A).card) := by
  refine AvoidZ50.avoid (Subset.refl _) hn hd _ ?_
  intro D hD he
  refine disjoint_left.mpr ?_
  intro e hm ht
  have hi := contains hm
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hi.1).1
  exact he _ hu _ ((edge_valid (SliceY50.mem.mp hD).1).mpr (by rwa [← hi.2])) hv

end InternalZ50
#print axioms InternalZ50.size
#print axioms InternalZ50.indep
