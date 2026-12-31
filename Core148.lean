module
public import Main147

@[expose] public section

/-! Freezing a nonempty set suffices for factorially many components.
The rest of the graph may still permit single-site changes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {V : Type} {G : Network V} {q : ℕ}

def hasCore148 (G : Network V) (q : ℕ) : Prop :=
  ∃ s : G.State (Fin q), ∃ S : Finset V, S.Nonempty ∧
    ∀ v ∈ S, ∀ i : Fin q, i ≠ s.val v → ∃ u ∈ S, u ∈ G.nb v ∧ s.val u = i

theorem core_reach148 [Fintype V] {s t : G.State (Fin q)} {S : Finset V}
    (hc : ∀ v ∈ S, ∀ i : Fin q, i ≠ s.val v → ∃ u ∈ S, u ∈ G.nb v ∧ s.val u = i)
    (h : Relation.ReflTransGen (G.move univ) s t) :
    ∀ v ∈ S, t.val v = s.val v := by
  induction h with
  | refl => exact fun _ _ => rfl
  | @tail y z _ hm ih =>
    obtain ⟨x,_,a,ha,rfl⟩ := hm
    intro v hv
    by_cases he : v = x
    · subst v
      rw [G.paint_at ha]
      by_contra hne
      obtain ⟨u,hu,hn,huc⟩ := hc x hv a hne
      exact (G.allowed x y a).mp ha u hn ((ih u hu).trans huc).symm
    exact (G.paint_off _ _ he).trans (ih v hv)

theorem components148 [Fintype V] (h : hasCore148 G q) : components140 G q := by
  obtain ⟨s,S,⟨v,hv⟩,hc⟩ := h
  have all_labels (i : Fin q) : ∃ u ∈ S, s.val u = i := by
    by_cases he : i = s.val v
    · exact ⟨v,hv,he.symm⟩
    obtain ⟨u,hu,_,he⟩ := hc v hv i he
    exact ⟨u,hu,he⟩
  let F : Equiv.Perm (Fin q) → G.State (Fin q) :=
    fun σ => ⟨σ ∘ s.val,fun x y hy => σ.injective.ne (s.property x y hy)⟩
  have faithful {σ τ : Equiv.Perm (Fin q)}
      (he : ∀ u ∈ S, (F τ).val u = (F σ).val u) : τ = σ := by
    apply Equiv.ext
    intro i
    obtain ⟨u,hu,rfl⟩ := all_labels i
    exact he u hu
  have hi : Function.Injective F :=
    fun _ _ he => faithful (fun u _ => congrArg (fun t : G.State (Fin q) => t.val u) he)
  refine ⟨univ.image F,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_perm,Fintype.card_fin]
  intro x hx y hy hxy
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hx
  obtain ⟨τ,_,rfl⟩ := mem_image.mp hy
  apply congrArg F
  apply faithful
  refine core_reach148 ?_ hxy
  intro u hu i hne
  obtain ⟨j,rfl⟩ := σ.surjective i
  obtain ⟨w,hw,hn,he⟩ := hc u hu j (fun e => hne (congrArg σ e))
  exact ⟨w,hw,hn,congrArg σ he⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.core_reach148
#print axioms PaperB.Overlap107.components148
