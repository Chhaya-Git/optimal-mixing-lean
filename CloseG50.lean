module
public import TreeG50

@[expose] public section

/-! Close the endpoints of the selected chords under the parent map. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace CloseG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open RootG50 TreeG50

def close (G : Network V) (g : V) (A : Finset V) := A ∪ A.image (dir G g)

omit [Fintype V] in
lemma size (G : Network V) (g : V) (A : Finset V) :
    (close G g A).card ≤ 2*A.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

omit [Fintype V] in
lemma direction (hv : v ∈ ball G g) : dir G g v ∈ G.nb g := by
  by_cases hx : v ∈ G.nb g
  · rwa [dir_child G hx]
  exact (dir_parent G hv hx).1

omit [Fintype V] in
lemma closed (ha : A ⊆ ball G g) :
    close G g A ⊆ ball G g ∧
    ∀ v ∈ close G g A, parent G g v ∈ insert g (close G g A) := by
  have hs : A.image (dir G g) ⊆ G.nb g := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact direction (ha hw)
  refine ⟨union_subset ha (hs.trans fun _ h => mem_ball_child G h),?_⟩
  intro v hv
  by_cases h : v ∈ G.nb g
  · simp [parent,h]
  have he : v ∈ A := (mem_union.mp hv).resolve_right (fun he => h (hs he))
  rw [parent,ite_eq_right h]
  exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ he))

lemma chord_data (hd : D ⊆ chords G g) :
    D ⊆ encode G ∧ vertices D ⊆ ball G g := by
  have he : ∀ e ∈ D, e ∈ encode G ∧ e.1 ∈ ball G g ∧ e.2 ∈ ball G g := by
    intro e h
    obtain ⟨⟨v,w⟩,hw,rfl⟩ := mem_image.mp (hd h)
    obtain ⟨hh,hv,_⟩ := mem_filter.mp hw
    obtain ⟨hv',hw'⟩ := mem_product.mp hh
    refine ⟨(encoded G v w).mpr hv,?_⟩
    rcases form v w with h|h <;> simp [h,hv',hw']
  refine ⟨fun e h => (he e h).1,?_⟩
  intro v hv
  rcases mem_union.mp hv with h|h
  · obtain ⟨e,h₁,rfl⟩ := mem_image.mp h
    exact (he e h₁).2.1
  obtain ⟨e,h₁,rfl⟩ := mem_image.mp h
  exact (he e h₁).2.2

end CloseG50
#print axioms CloseG50.closed
#print axioms CloseG50.chord_data
