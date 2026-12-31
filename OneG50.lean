module
public import WitnessG50

@[expose] public section

/-! The radius-one case has a smaller witness. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace OneG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open RootG50 TreeG50 WitnessG50

lemma link {e : V × V} (h : e ∈ encode G ∩ keys (G.nb g)) :
    e ∈ chords G g ∧ e.1 ∈ G.nb g ∧ e.2 ∈ G.nb g := by
  obtain ⟨he,hk⟩ := mem_inter.mp h
  have hu := (GraphY50.ends (encode_sub G he)).1
  rw [hu] at he hk
  obtain ⟨hx,hy,_⟩ := EdgesT50.mem.mp hk
  exact ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_ball_child G hx,mem_ball_child G hy⟩,(encoded _ _ _).mp he,
    by simp [tree,hx,hy]⟩,hu.symm⟩,hx,hy⟩

lemma from_nb (ht : t ≤ (encode G ∩ keys (G.nb g)).card) :
    witness G g (2*t) t := by
  obtain ⟨D,_,hd,he⟩ := exists_subsuperset_card_eq (empty_subset (encode G ∩ keys (G.nb g)))
    (by simp : (∅:Links V).card ≤ t) ht
  have hv : vertices D ⊆ G.nb g := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,h₁,rfl⟩ := mem_image.mp h
      exact (link (hd h₁)).2.1
    obtain ⟨e,h₁,rfl⟩ := mem_image.mp h
    exact (link (hd h₁)).2.2
  exact from_set (fun _ h => (link (hd h)).1)
    (hv.trans fun _ h => mem_ball_child G h) (Subset.refl _)
    (fun _ h => by simp [parent,hv h]) ((vc D).trans_eq (by rw [he])) he.ge

theorem triangle (ht : RegularB50.triangle G g) :
    witness G g 2 1 := by
  unfold RegularB50.triangle Independent44.Indep at ht
  push Not at ht
  obtain ⟨v,hv,w,he,hw⟩ := ht
  have hn : v ≠ w := fun e => G.loopless w (e ▸ he)
  apply from_nb (t:=1)
  exact card_pos.mpr ⟨key v w,mem_inter.mpr ⟨(encoded G v w).mpr he,EdgesT50.mem.mpr
    ⟨hv,hw,hn⟩⟩⟩

end OneG50
#print axioms OneG50.from_nb
#print axioms OneG50.triangle
