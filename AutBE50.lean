module
public import ProjectBE50

@[expose] public section

/-! Order-preserving fibres of a label map have at most the product of factorials of the multiplicities. -/
noncomputable section
open scoped Classical
open Finset Real
namespace AutBE50
set_option maxHeartbeats 1700000
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : X → I} {f : I → ℕ} {n d m s t : ℕ}

open HistBE50 ProjectBE50

abbrev fiber (g : X → I) (i : I) := {x // g x = i}

def restrict (e : ↥(maps g g)) (i : I) : Equiv.Perm (fiber g i) where
  toFun x := ⟨e.1 x.1,(congrFun (ProjectBE50.mem.mp e.2) x.1).trans x.2⟩
  invFun x := ⟨e.1.symm x.1,by
    have h := congrFun (ProjectBE50.mem.mp e.2) (e.1.symm x.1)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h.symm.trans x.2⟩
  left_inv x := Subtype.ext (e.1.symm_apply_apply _)
  right_inv x := Subtype.ext (e.1.apply_symm_apply _)

omit [Fintype I] in
lemma injective : Function.Injective (restrict (g:=g)) := by
  intro a b h
  refine Subtype.ext (Equiv.ext fun x => ?_)
  exact congrArg Subtype.val (DFunLike.congr_fun (congrFun h (g x)) ⟨x,rfl⟩)

lemma bound (g : X → I) : (maps g g).card ≤ ∏ i, (freq g i).factorial := by
  have h := Fintype.card_le_of_injective (restrict (g:=g)) injective
  rw [Fintype.card_coe,Fintype.card_pi] at h
  refine h.trans_eq (prod_congr rfl fun i _ => ?_)
  rw [Fintype.card_equiv (Equiv.refl _)]
  exact congrArg Nat.factorial (Fintype.card_subtype (fun x => g x = i))

lemma realize (X : Type*) [Fintype X] (f : I → ℕ) (h : ∑ i, f i = Fintype.card X) :
    ∃ g : X → I, freq g = f := by
  let T := Σ i, Fin (f i)
  have he : Fintype.card X = Fintype.card T := by simp [T,Fintype.card_sigma,h]
  let e := Fintype.equivOfCardEq he
  refine ⟨Sigma.fst ∘ e,?_⟩
  rw [perm]
  funext i
  rw [HistBE50.sum,Fintype.sum_sigma]
  simp [apply_ite Finset.card]

theorem volume (X : Type*) [Fintype X] (f : I → ℕ) (h : ∑ i, f i = Fintype.card X) :
    (Fintype.card X).factorial ≤ (slice X f).card * ∏ i, (f i).factorial := by
  obtain ⟨g,rfl⟩ := realize X f h
  exact (size g (Equiv.refl X)).trans_le (Nat.mul_le_mul_left _ (bound g))

end AutBE50
#print axioms AutBE50.volume
