module
public import Constants50Replay

@[expose] public section

/-! Counts of oriented edges, with endpoint exclusions allowed. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace ArcsZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

def out (G : Network V) (A : Finset V) :=
  (A ×ˢ univ).filter fun e => e.2 ∈ G.nb e.1

def arcs (G : Network V) := out G univ

def avoid (G : Network V) (A B : Finset V) :=
  (arcs G).filter fun e => e.1 ∉ A ∧ e.2 ∉ B

variable {e : V × V}

lemma mem_out : e ∈ out G A ↔ e.1 ∈ A ∧ e.2 ∈ G.nb e.1 := by simp [out]

lemma mem : e ∈ arcs G ↔ e.2 ∈ G.nb e.1 := by simp [arcs,mem_out]

lemma size (h : ∀ x, (G.nb x).card = d) (A : Finset V) : (out G A).card = A.card*d := by
  rw [show (out G A).card = ∑ _ ∈ out G A, (1:ℕ) by simp,out,sum_filter,sum_product]
  simp [h]

lemma total (h : ∀ x, (G.nb x).card = d) : (arcs G).card = Fintype.card V * d := by
  rw [arcs,size h,card_univ]

lemma lower (h : ∀ x, (G.nb x).card = d) (A B : Finset V) :
    Fintype.card V*d ≤ (avoid G A B).card + (A.card+B.card)*d := by
  have hs : arcs G ⊆ avoid G A B ∪ (out G A ∪ (out G B).image Prod.swap) := by
    rintro ⟨v,w⟩ hw
    have he : w ∈ G.nb v := mem.mp hw
    by_cases hv : v ∈ A
    · exact mem_union_right _ (mem_union_left _ (mem_out.mpr ⟨hv,he⟩))
    by_cases hb : w ∈ B
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨(w,v),mem_out.mpr ⟨hb,(G.sym _ _).mp he⟩,rfl⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hw,hv,hb⟩)
  have ht := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  simpa only [total h,size h,add_mul] using ht

end ArcsZ50
#print axioms ArcsZ50.total
#print axioms ArcsZ50.lower
