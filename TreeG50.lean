module
public import RootG50

@[expose] public section

/-! Use the breadth-first tree already chosen by the local experiments. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace TreeG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open RootG50

def treeKeys (G : Network V) (g : V) (A : Finset V) :=
  A.image fun v => key v (parent G g v)

def chords (G : Network V) (g : V) := canonical (extra G g)

lemma parent_injective (ha : A ⊆ ball G g) :
    (treeKeys G g A).card = A.card := by
  refine card_image_iff.mpr ?_
  intro v hv w hw he
  rcases same_key.mp he with h|⟨h₁,h₂⟩
  · exact h.1
  have hpg : parent G g w ≠ g := h₁ ▸ (mem_erase.mp (ha hv)).1
  have hvg : v ∈ G.nb g := h₁.symm ▸ ((parent_data G (ha hw)).2.2 hpg).1
  have hpg' : parent G g v ≠ g := h₂.symm ▸ (mem_erase.mp (ha hw)).1
  exact False.elim (((parent_data G (ha hv)).2.2 hpg').2.1 hvg)

lemma non_tree (hv : v ∈ ball G g) : key v (parent G g v) ∉ chords G g := by
  intro h
  obtain ⟨⟨x,y⟩,he,hk⟩ := mem_image.mp h
  change key x y = key v (parent G g v) at hk
  rcases same_key.mp hk with ⟨rfl,h₁⟩|⟨h₁,rfl⟩
  · rw [h₁] at he
    exact (mem_sdiff.mp (parent_edge G hv).1).2 he
  rw [h₁] at he
  exact (mem_sdiff.mp (parent_edge G hv).2).2 he

lemma separate (ha : A ⊆ ball G g) (hd : D ⊆ chords G g) :
    Disjoint (treeKeys G g A) D := by
  refine disjoint_left.mpr ?_
  intro e he he'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  exact non_tree (ha hv) (hd he')

lemma tree_sub (ha : A ⊆ ball G g) (hp : ∀ v ∈ A, parent G g v ∈ insert g A) :
    treeKeys G g A ⊆ encode G ∩ keys (insert g A) := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  have ht := (parent_data G (ha hv)).2.1
  exact mem_inter.mpr ⟨(encoded _ _ _).mpr ht,EdgesT50.mem.mpr
    ⟨mem_insert_of_mem hv,hp v hv,fun h => G.loopless v (by rwa [← h] at ht)⟩⟩

end TreeG50
#print axioms TreeG50.parent_injective
#print axioms TreeG50.separate
