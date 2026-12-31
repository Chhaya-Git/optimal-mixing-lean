module
public import Main98
public import RouteBB50

@[expose] public section

open scoped Classical
namespace PaperB.Clear97

/-- At each stage clear one active colour, while keeping every site
outside the stage fixed at the end of the path. -/
def CanClear99 {V : Type*} [Fintype V] (G : Network V) (U : Finset V)
    (C : Type*) [Fintype C] (m : ℕ) : Prop :=
  ∀ (S : Finset V) (B : Finset C) (j : ℕ) (s : G.State C),
    S ⊆ U → j < m → B.card + j = Fintype.card C → S.card*m ≤ (m-j)*U.card →
    (∀ x ∈ S, s.val x ∈ B) → (∀ x ∈ U, x ∉ S → s.val x ∉ B) →
    ∀ i ∈ B, ∃ a, Relation.ReflTransGen (G.move U) s a ∧
      (∀ x ∉ S, a.val x = s.val x) ∧ ∀ x ∈ S, a.val x ∈ B.erase i

end PaperB.Clear97
#print axioms PaperB.Clear97.CanClear99
