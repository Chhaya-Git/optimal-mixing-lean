module
public import System128
public import Force128

@[expose] public section

/-! A prescribed permutation of a finite vertex set describes the successor on each component. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1900000

variable {A : Type} [Fintype A] {d n : ℕ}

def realizes128 {V : Type} (π : Equiv.Perm A) (p : V × Fin d → V × Fin d)
    (x : system128 A V d) :=
  good128 x ∧ ∀ i, p (port128 x i true) = port128 x (π i) false

theorem perm_prob128 (π : Equiv.Perm A) (h : Even (n*d))
    {x : system128 A (Fin n) d} (hx : good128 x) :
    ((univ.filter fun σ : space125 d n =>
      realizes128 π (mate115 (deal125 h) σ) x).card : ℝ) / Fintype.card (space125 d n) =
      chance128 (Fintype.card A) (n*d/2) := by
  let u := (Fintype.equivFin A).symm
  let e := Equiv.prodCongr u (Equiv.refl Bool)
  have hh := force128 (deal125 h) (e.toEmbedding.trans (endpoints128 hx π))
  rw [←hh]
  congr 3
  all_goals try exact Subsingleton.elim _ _
  ext σ
  simp only [mem_filter,mem_univ,true_and,realizes128,hx]
  constructor
  · exact fun hr i => hr (u i)
  intro hr i
  obtain ⟨j,rfl⟩ := u.surjective i
  exact hr j

end PaperB.Overlap107
#print axioms PaperB.Overlap107.perm_prob128
