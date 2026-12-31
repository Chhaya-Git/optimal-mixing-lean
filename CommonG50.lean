module
public import OneG50

@[expose] public section

/-! Three common neighbours yield a witness with at most five vertices and at least six edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace CommonG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open RootG50

omit [Fintype V] in
theorem common (hn : g ≠ x) (h : 3 ≤ (G.nb g ∩ G.nb x).card) :
    witness G g 4 2 := by
  obtain ⟨A,_,ha,he⟩ := exists_subsuperset_card_eq (empty_subset (G.nb g ∩ G.nb x))
    (by simp : (∅:Finset V).card ≤ 3) h
  have hg : g ∉ A := fun h => G.loopless g (mem_inter.mp (ha h)).1
  have hx : x ∉ A := fun h => G.loopless x (mem_inter.mp (ha h)).2
  have hg' : g ∉ insert x A := by simp [hn,hg]
  have hu : A ⊆ G.nb g ∩ insert x A :=
    subset_inter (ha.trans inter_subset_left) (subset_insert x A)
  have hv : A ⊆ G.nb x ∩ A := subset_inter (ha.trans inter_subset_right) (Subset.refl _)
  have hu' := card_le_card hu
  have hv' := card_le_card hv
  refine ⟨insert g (insert x A),mem_insert_self _ _,?_,?_⟩
  · simp [hg',hx,he]
  rw [G.incid_insert hg',G.incid_insert hx,card_insert_of_notMem hg',card_insert_of_notMem hx]
  omega

end CommonG50
#print axioms CommonG50.common
