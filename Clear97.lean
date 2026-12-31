module
public import Replace97
public import Closure97
public import Greedy97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93
variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank : C} {T : Finset V} {r : V → ℕ}

variable [DecidableEq C] {S D R : Finset V} {b : C} {k B : ℕ} {L : V → Finset C}

/-- Sites originally using a candidate of x. -/
def blockers (G : Network V) (s : V → C) (x : V) (M : Finset C) :=
  (G.nb x).filter fun y => s y ∈ M

def users (S : Finset V) (s : V → C) (b : C) := S.filter fun y => s y = b

def suitable (blank b : C) (A : V → Finset C) (k : ℕ) (x : V) (M : Finset C) :=
  k ≤ M.card ∧ M ⊆ A x ∧ blank ∉ M ∧ b ∉ M

structure Choices (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S D R : Finset V) (k B : ℕ) (L : V → Finset C) (r : V → ℕ) : Prop where
  live : ∀ x ∈ S, s x ≠ blank
  inner : R ⊆ D
  outer : D ⊆ S
  good : ∀ x ∈ S, suitable blank b A k x (L x)
  free : ∀ x ∈ S, x ∉ D → blockers G s x (L x) = ∅
  few : ∀ x ∈ D, (blockers G s x (L x)).card ≤ B
  layer : ∀ x ∈ D \ R, blockers G s x (L x) ⊆ S \ D
  back : ∀ x ∈ S, ∀ y ∈ blockers G s x (L x), y ∈ S ∧ r y < r x

def allowance (I D R : Finset V) (B : ℕ) :=
  B*(I ∩ D).card + (1+B)^2*R.card

/-- One proper candidate assignment on the closure clears every user of
b. Each changed site uses just one single-site move. -/
theorem Choices.clear (h : Choices G blank b A s S D R k B L r)
    (hs : Admissible G blank A s)
    (hd : ∀ U ⊆ S, U.Nonempty →
      (U \ users S s b).card ≤ allowance (users S s b) D R B →
      ∑ x ∈ U, (G.nb x ∩ U).card < k*U.card) :
    ∃ v, Reach G blank A s v ∧ (∀ x ∈ S, v x ≠ b) ∧ (∀ x ∉ S, v x = s x) := by
  let _ : Nonempty C := ⟨b⟩
  let I := users S s b
  let arrows := fun x => blockers G s x (L x)
  obtain ⟨W,hi,hw,hcl,hbound⟩ := closure97 I D R S arrows h.inner h.outer
    (filter_subset _ _) (fun x hx _ hy => (h.back x hx _ hy).1) h.free h.layer h.few
  have hdeg (U : Finset V) (hu : U ⊆ W) (hne : U.Nonempty) :
      ∑ x ∈ U, (G.nb x ∩ U).card < k*U.card :=
    hd U (hu.trans hw) hne ((card_le_card (sdiff_subset_sdiff hu (Subset.refl I))).trans hbound)
  obtain ⟨f,hf,hproper⟩ := greedy_sum G W L (fun x hx => (h.good x (hw hx)).1) hdeg
  have horder : Order G blank A s f W r := by
    refine ⟨fun x hx => h.live x (hw hx),?_,?_,hproper,?_⟩
    · intro x hx he
      exact (h.good x (hw hx)).2.2.1 (he ▸ hf x hx)
    · exact fun x hx => (h.good x (hw hx)).2.1 (hf x hx)
    · intro x hx y hy he
      have ho : y ∈ arrows x := mem_filter.mpr ⟨hy,he.symm ▸ hf x hx⟩
      exact ⟨hcl x hx ho,(h.back x (hw hx) y ho).2⟩
  refine ⟨patch s f W,horder.path hs,?_,?_⟩
  · intro x hx he
    by_cases hm : x ∈ W
    · rw [patch,ite_eq_left hm] at he
      exact (h.good x hx).2.2.2 (he ▸ hf x hm)
    · rw [patch,ite_eq_right hm] at he
      exact hm (hi (mem_filter.mpr ⟨hx,he⟩))
  · intro x hx
    exact ite_eq_right (mt (@hw x) hx)

end PaperB.Clear97
#print axioms PaperB.Clear97.Choices.clear
