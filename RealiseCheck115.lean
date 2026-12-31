module
public import Orbit115

@[expose] public section

/-! Double counting for a family of shuffle events. We allow any
enumeration of permutations, since shuffling a product type may use
its componentwise equality decision procedure. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {I A B : Type} [Fintype I]

private abbrev permEnumeration115 (I : Type) [Fintype I] : Fintype (Equiv.Perm I) := inferInstance

theorem shuffle_family115 [pi : Fintype (Equiv.Perm I)] (s : Finset B) (L : B → I → A)
    (E : (I → A) → Prop) :
    (∑ σ : Equiv.Perm I, ((s.filter fun f => E (L f ∘ σ)).card : ℝ)) /
      Fintype.card (Equiv.Perm I) = ∑ f ∈ s, shuffle115 (L f) E := by
  have he : pi = permEnumeration115 I := Subsingleton.elim _ _
  subst pi
  simp only [shuffle115,←sum_boole]
  rw [sum_comm,Finset.sum_div]
end PaperB.Overlap107
#print axioms PaperB.Overlap107.shuffle_family115
