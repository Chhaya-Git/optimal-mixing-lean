module
public import Orbit115

@[expose] public section

/-! A permutation preserving a labelling is exactly a choice of a
permutation of each fibre. Counting these choices gives the multinomial
formula without dividing by the size of a stabilizer. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {I A : Type}

def stabilizer_equiv118 (f : I → A) :
    {σ : Equiv.Perm I // f ∘ σ = f} ≃ ((a : A) → Equiv.Perm {i // f i = a}) where
  toFun σ a := {
    toFun := fun i => ⟨σ.1 i.1,(congrFun σ.2 i.1).trans i.2⟩
    invFun := fun i => ⟨σ.1.symm i.1,(congrFun σ.2 (σ.1.symm i.1)).symm.trans
        ((congrArg f (σ.1.apply_symm_apply i.1)).trans i.2)⟩
    left_inv := fun i => Subtype.ext (σ.1.symm_apply_apply i.1)
    right_inv := fun i => Subtype.ext (σ.1.apply_symm_apply i.1) }
  invFun π := ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv f)),
    funext fun i => (π (f i) ⟨i,rfl⟩).property⟩
  left_inv σ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv π := by
    funext a
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

variable [Fintype I] [Fintype A]

theorem stabilizer118 (f : I → A) :
    (univ.filter fun σ : Equiv.Perm I => f ∘ σ = f).card =
      ∏ a, (hist115 f a).factorial := by
  rw [←Fintype.card_subtype,Fintype.card_congr (stabilizer_equiv118 f),Fintype.card_pi]
  exact prod_congr rfl fun a _ => by rw [Fintype.card_perm,Fintype.card_subtype,hist115]

theorem multinomial118 (f : I → A) :
    (univ.filter fun g : I → A => table115 g = table115 f).card *
      (∏ a, (hist115 f a).factorial) = (Fintype.card I).factorial := by
  have h := perm_count115 f (fun _ => True)
  simp only [filter_true,card_univ,and_true,Fintype.card_perm,stabilizer118] at h
  exact h.symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.stabilizer_equiv118
#print axioms PaperB.Overlap107.stabilizer118
#print axioms PaperB.Overlap107.multinomial118
