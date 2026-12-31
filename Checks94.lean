module
public import Variance94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44

variable {V C Ω : Type*} [Fintype V] [Fintype C] [DecidableEq C] [Fintype Ω]
    {G : Network V} {blank : C} {A : V → Finset C} {ℓ : ℝ} {hl : 2 ≤ ℓ}
    {P : (V → C) → V → Prop} {S : Finset V} {states : Ω → V → C}

omit [Fintype V] in
theorem local_change (G : Network V) (blank : C) (A : V → Finset C) :
    LocalEvent G (canChange G blank A) := by
  intro x s t h
  rw [canChange,canChange,h.options blank A]

omit [Fintype V] in
theorem local_size (G : Network V) (blank : C) (A : V → Finset C) (b : ℝ) :
    LocalEvent G (short G blank A b) := by
  intro x s t h
  simp only [short,size,h.options blank A]

theorem test_iff (G : Network V) (blank : C) (A : V → Finset C) (s : V → C)
    (hl : 2 ≤ ℓ) (S : Finset V) (P : (V → C) → V → Prop) (fmin : ℝ) :
    (actual G blank A s).localTest G hl S P fmin ↔
    |∑ x ∈ S, residual G blank A hl P x s| ≤ Fintype.card V*fmin/10 := by
  have hi : ∑ x ∈ S, ind (P s x) = ((S.filter (P s)).card:ℝ) := by
    unfold ind
    rw [sum_boole]
  simp only [residual,sum_sub_distrib,hi,Lists.localTest,Lists.after]

theorem Stationary.bad (h : Stationary G blank A hl S states)
    (hp : LocalEvent G P) {d : ℕ} (hr : ∀ x, (G.nb x).card = d)
    [Nonempty V] {fmin : ℝ} (hf : 0 < fmin) :
    ((univ.filter fun ω => ¬(actual G blank A (states ω)).localTest G hl S P fmin).card:ℝ)
      ≤ (S.card:ℝ)*((d:ℝ)+1)^3/(Fintype.card V*fmin/10)^2*Fintype.card Ω := by
  let t := (Fintype.card V:ℝ)*fmin/10
  have ht : 0 < t := by unfold t; positivity
  have hx := h.tail hp hr ht
  simp only [test_iff,not_le]
  exact hx

/-- The two local inequalities of §8 have a single simultaneous
exceptional set. No independence between these two tests is required. -/
theorem Stationary.tests [Nonempty V] (h : Stationary G blank A hl S states)
    {d : ℕ} (hr : ∀ x, (G.nb x).card = d) (b : ℝ) {fmin : ℝ} (hf : 0 < fmin) :
    ∃ E : Finset Ω,
      (E.card:ℝ) ≤ 2*((S.card:ℝ)*((d:ℝ)+1)^3/(Fintype.card V*fmin/10)^2*Fintype.card Ω) ∧
      ∀ ω ∉ E, let D := actual G blank A (states ω)
               D.localTest G hl S (canChange G blank A) fmin ∧
               D.localTest G hl S (short G blank A b) fmin := by
  let bad := fun P => univ.filter fun ω =>
    ¬(actual G blank A (states ω)).localTest G hl S P fmin
  let E₁ := bad (canChange G blank A)
  let E₂ := bad (short G blank A b)
  refine ⟨E₁ ∪ E₂,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le E₁ E₂)).trans ?_
    rw [Nat.cast_add,two_mul]
    exact add_le_add (h.bad (local_change G blank A) hr hf)
      (h.bad (local_size G blank A b) hr hf)
  · intro ω hω
    simp only [E₁,E₂,bad,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hω
    exact hω

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Stationary.tests
