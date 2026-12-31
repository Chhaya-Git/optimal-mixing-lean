module
public import Sparse50Replay

@[expose] public section

/-! A small dense subgraph containing the root is a witness for excess edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace RootG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

def witness (G : Network V) (g : V) (m t : ℕ) :=
  ∃ A : Finset V, g ∈ A ∧ A.card ≤ m+1 ∧ 2*(A.card-1+t) ≤ G.incid A

def canonical (D : Links V) := D.image fun e => key e.1 e.2

lemma cover (D : Links V) :
    D ⊆ canonical D ∪ (canonical D).image Prod.swap := by
  rintro ⟨x,y⟩ he
  have ht : key x y ∈ canonical D := mem_image.mpr ⟨(x,y),he,rfl⟩
  rcases form x y with hu|hu
  · exact mem_union_left _ (hu ▸ ht)
  exact mem_union_right _ (mem_image.mpr ⟨_,ht,by rw [hu]; rfl⟩)

lemma size (D : Links V) : D.card ≤ 2*(canonical D).card := by
  rw [two_mul]
  exact (card_le_card (cover D)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

def vertices (D : Links V) := D.image Prod.fst ∪ D.image Prod.snd

omit [Fintype V] in
lemma vc (D : Links V) : (vertices D).card ≤ 2*D.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype V] in
lemma ends {e : V × V} (h : e ∈ D) : e.1 ∈ vertices D ∧ e.2 ∈ vertices D :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

lemma encoded (G : Network V) (x y : V) : key x y ∈ encode G ↔ y ∈ G.nb x := by
  rw [← edge_valid (encode_sub G),decode]

lemma inside (h : D ⊆ encode G) (hs : vertices D ⊆ A) : D ⊆ encode G ∩ keys A := by
  intro e he
  obtain ⟨h₁,h₂⟩ := GraphY50.ends (encode_sub G (h he))
  refine mem_inter.mpr ⟨h he,?_⟩
  rw [h₁]
  exact EdgesT50.mem.mpr ⟨hs (ends he).1,hs (ends he).2,h₂⟩

end RootG50
#print axioms RootG50.size
#print axioms RootG50.inside
