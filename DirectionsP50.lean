module
public import Cover50Replay

@[expose] public section

/-! Sum a test over both orientations of each canonical edge. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace DirectionsP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

open ArcsZ50
variable (h : D ⊆ GraphY50.all V)
include h

lemma arrows :
    arcs (graphOf D) = D ∪ D.image Prod.swap := by
  ext e
  rw [ArcsZ50.mem,edge_valid h,mem_union]
  constructor
  · intro he
    rcases form e.1 e.2 with h'|h'
    · rw [h'] at he
      exact Or.inl he
    exact Or.inr (mem_image.mpr ⟨_,he,by rw [h']; rfl⟩)
  rintro (he|he)
  · rwa [← (ends (h he)).1]
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  rw [Prod.fst_swap,Prod.snd_swap,EdgesT50.sym,← (ends (h hf)).1]
  exact hf

lemma disjoint : Disjoint D (D.image Prod.swap) := by
  refine disjoint_left.mpr ?_
  intro e he he'
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he'
  have hx : f.swap = f := (ends (h he)).1.trans
    ((EdgesT50.sym _ _).trans (ends (h hf)).1.symm)
  exact (ends (h hf)).2 (congrArg Prod.snd hx)

lemma sum (f : V × V → ℝ) :
    (∑ e ∈ arcs (graphOf D), f e) = ∑ e ∈ D, (f e + f e.swap) := by
  rw [arrows h,sum_union (disjoint h),sum_image Prod.swap_injective.injOn,sum_add_distrib]

end DirectionsP50
#print axioms DirectionsP50.sum
