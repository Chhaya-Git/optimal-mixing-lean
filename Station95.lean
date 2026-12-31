module
public import Balance95
public import Reverse95
public import Checks94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

/-- The finite set of assignments reachable by single-site steps. -/
abbrev Class (G : Network V) (blank : C) (A : V → Finset C) (s : V → C) :=
  {t : V → C // Reach G blank A s t}

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem class_nonempty (G : Network V) (blank : C) (A : V → Finset C) (s : V → C) :
    Nonempty (Class G blank A s) := ⟨⟨s,Relation.ReflTransGen.refl⟩⟩

/-- Uniform measure on each component is invariant under every
admissible independent-set rule. -/
theorem Rule.stationary (Q : Rule G blank A) (hi : Indep G J) (hs : Admissible G blank A s)
    (f : (V → C) → ℝ) :
    (∑ w : Class G blank A s, average (Q.draw w.val) f
        (sites G blank A J w.val).toList w.val) =
      ∑ w : Class G blank A s, f w.val := by
  refine Eq.trans ?_ (invariant (Reach G blank A s) (Q.mass J) ?_ ?_ ?_ f)
  · apply sum_congr rfl
    intro w _
    exact avg_atoms _ _ _ _
  · intro x _
    exact rowsum _ _ _
  · intro x hx y hxy
    exact hx.trans (Rule.connected hi (hx.valid hs) hxy)
  · intro x hx y hy
    exact Q.balance hi (hx.valid hs) (hy.valid hs)

theorem stationary {ℓ : ℝ} (hl : 2 ≤ ℓ) (hs : Admissible G blank A s) (S : Finset V) :
    Stationary G blank A hl S (fun w : Class G blank A s => w.val) := by
  intro x _ f
  exact (partialRule G blank A hl).stationary (Shape45.S_indep G x x x) hs f

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Rule.stationary
#print axioms PaperB.Redraw93.stationary
