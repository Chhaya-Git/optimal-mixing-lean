module
public import PermutationBV50

@[expose] public section

/-! Randomly permuting the outside stubs preserves the law of a deal. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace OrbitBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open EdgeBL50 PermutationBV50

variable {u : V → I} {o : I}

abbrev Exterior (X : Finset V) (d : ℕ) := ↥X × Fin d

def embed (X : Finset V) (d : ℕ) : Exterior X d ≃ {e : V × Fin d // e.1 ∈ X} where
  toFun x := ⟨(x.1.val,x.2),x.1.property⟩
  invFun x := (⟨x.val.1,x.property⟩,x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def partner (e : Deals V d m) (s : V × Fin d) := e (mate (e.symm s))

def labels (X : Finset V) (u : V → I) (e : Deals V d m) (s : Exterior X d) :=
  u (partner e (embed X d s)).1

def permute (m : ℕ) (σ : Equiv.Perm (Exterior X d)) : Equiv.Perm (Deals V d m) :=
  Equiv.equivCongr (Equiv.refl _) (σ.extendDomain (embed X d)).symm

omit [Fintype V] [Fintype I] in
lemma invariant (ho : ∀ x ∈ X, u x=o) (σ : Equiv.Perm (Exterior X d)) (s : V × Fin d) :
    u ((σ.extendDomain (embed X d)) s).1=u s.1 := by
  by_cases hs : s.1 ∈ X
  · rw [Equiv.Perm.extendDomain_apply_subtype σ (embed X d) (b:=s) hs,ho _ hs]
    exact ho _ (embed X d _).property
  rw [Equiv.Perm.extendDomain_apply_not_subtype σ (embed X d) (b:=s) hs]

omit [Fintype V] [Fintype I] in
lemma rotate (ho : ∀ x ∈ X, u x=o) (σ : Equiv.Perm (Exterior X d)) (e : Deals V d m) :
    labels X u (permute m σ e) = labels X u e ∘ σ := by
  funext s
  change u (((σ.extendDomain (embed X d)).symm (e (mate (e.symm
    ((σ.extendDomain (embed X d)) (embed X d s)))))).1) = _
  rw [Equiv.Perm.extendDomain_symm,invariant ho,Equiv.Perm.extendDomain_apply_image]
  rfl

omit [Fintype I] in
lemma moments (X : Finset V) (u : V → I) (a : I → ℝ) (e : Deals V d m) :
    energy (a ∘ labels X u e) ≤ (d:ℝ)*energy (a ∘ u) := by
  have hi (s t : V × Fin d) (h : partner e s=partner e t) : s=t := by
    have ht := congrArg mate (e.injective h)
    rw [back,back] at ht
    exact e.symm.injective ht
  have he : (∑ s : V × Fin d, a (u s.1)^2) = (d:ℝ)*energy (a ∘ u) := by
    simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      energy,Function.comp_apply,← mul_sum]
  let F (s : Exterior X d) := partner e (embed X d s)
  have hf : Set.InjOn F ↑(univ : Finset (Exterior X d)) := fun s _ t _ h =>
    (embed X d).injective (Subtype.ext (hi _ _ h))
  rw [← he]
  refine le_trans (b:=∑ s ∈ univ.image F, a (u s.1)^2) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
  rw [sum_image hf]
  exact le_rfl

end OrbitBV50
#print axioms OrbitBV50.rotate
