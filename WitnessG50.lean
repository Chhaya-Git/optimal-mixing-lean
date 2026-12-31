module
public import CloseG50

@[expose] public section

/-! Extract a small connected witness from an arbitrary number of extra edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace WitnessG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open RootG50 TreeG50 CloseG50

lemma from_set (hd : D ⊆ chords G g) (ha : A ⊆ ball G g) (hs : vertices D ⊆ A)
    (hp : ∀ v ∈ A, parent G g v ∈ insert g A) (hm : A.card ≤ m) (ht : t ≤ D.card) :
    witness G g m t := by
  have h₁ := tree_sub ha hp
  have h₂ := inside (chord_data hd).1 (hs.trans (subset_insert g A))
  have h₃ := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint (separate ha hd),parent_injective ha] at h₃
  have hg : g ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
  refine ⟨insert g A,mem_insert_self _ _,(card_insert_le _ _).trans (Nat.add_le_add_right hm _),?_⟩
  rw [InsideI50.incid,card_insert_of_notMem hg]
  omega

lemma from_edges (hd : D ⊆ chords G g) (ht : D.card = t) :
    witness G g (4*t) t := by
  obtain ⟨ha,hp⟩ := closed (chord_data hd).2
  refine from_set hd ha subset_union_left hp ?_ ht.ge
  have hu := CloseG50.size G g (vertices D)
  have he := vc D
  omega

theorem from_extra (ht : 2*(t-1) < (extra G g).card) :
    witness G g (4*t) t := by
  have hc := RootG50.size (extra G g)
  have hu : t ≤ (chords G g).card := by unfold chords; omega
  obtain ⟨D,_,hd,he⟩ := exists_subsuperset_card_eq (empty_subset (chords G g))
    (by simp : (∅:Links V).card ≤ t) hu
  exact from_edges hd he

theorem from_count (ht : 2*((ball G g).card + (t-1)) < (edges G g).card) :
    witness G g (4*t) t := by
  apply from_extra
  have := extra_card G g
  omega

end WitnessG50
#print axioms WitnessG50.from_set
#print axioms WitnessG50.from_count
