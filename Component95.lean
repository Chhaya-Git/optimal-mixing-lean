module
public import Allowed95

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V C : Type*} {G : Network V} {blank : C} {A : V → Finset C}
    {s t u : V → C}

/-- One legal single-site recolouring, keeping the set of blank sites fixed. -/
def Step (G : Network V) (blank : C) (A : V → Finset C) (s t : V → C) : Prop :=
  Admissible G blank A t ∧ (∀ y, t y = blank ↔ s y = blank) ∧
    ∃ x, ∀ y, y ≠ x → t y = s y

def Reach (G : Network V) (blank : C) (A : V → Finset C) (s t : V → C) : Prop :=
  Relation.ReflTransGen (Step G blank A) s t

theorem Reach.valid (h : Reach G blank A s t) (hs : Admissible G blank A s) :
    Admissible G blank A t := by
  induction h with
  | refl => exact hs
  | tail _ hstep _ => exact hstep.1

theorem Reach.blank_eq (h : Reach G blank A s t) :
    ∀ y, t y = blank ↔ s y = blank := by
  induction h with
  | refl => exact fun _ => Iff.rfl
  | tail _ hstep ih => exact fun y => (hstep.2.1 y).trans (ih y)

theorem Reach.active_eq [Fintype V] [DecidableEq C] (h : Reach G blank A s t) :
    active t blank = active s blank := by
  ext y
  rw [mem_active, mem_active]
  exact not_congr (h.blank_eq y)

theorem Reach.trans (h : Reach G blank A s t) (h' : Reach G blank A t u) :
    Reach G blank A s u :=
  Relation.ReflTransGen.trans h h'

/-- Two admissible colourings that differ on an independent set can
be connected by changing its vertices one at a time. -/
theorem parallel_reach (hs : Admissible G blank A s) (ht : Admissible G blank A t)
    (he : ∀ y, t y = blank ↔ s y = blank) (R : Finset V)
    (hi : Independent44.Indep G R) (hoff : ∀ y ∉ R, t y = s y) :
    Reach G blank A s t := by
  induction R using Finset.induction_on generalizing t with
  | empty =>
    have hts : t = s := funext fun y => hoff y (notMem_empty _)
    subst t
    exact Relation.ReflTransGen.refl
  | @insert x R _ ih =>
    -- Leave x at its original colour until the last step.
    let v := Function.update t x (s x)
    have vx : v x = s x := Function.update_self _ _ _
    have vo (y : V) (hy : y ≠ x) : v y = t y := Function.update_of_ne hy _ _
    have ve (y : V) : v y = blank ↔ s y = blank := by
      by_cases hy : y = x
      · subst y
        rw [vx]
      · rw [vo y hy, he y]
    have fixed (y : V) (hy : y ∈ G.nb x) : v y = s y := by
      have hn := hi x (mem_insert_self _ _) y hy
      exact (vo y (fun heq => hn (heq ▸ mem_insert_self x R))).trans (hoff y hn)
    have hv : Admissible G blank A v := by
      constructor
      · intro y hy z hz
        by_cases hyx : y = x
        · subst y
          rw [vx] at hy ⊢
          rw [fixed z hz]
          exact hs.proper x hy z hz
        by_cases hzx : z = x
        · subst z
          have hsy := fixed y ((G.sym y x).mp hz)
          rw [hsy] at hy ⊢
          rw [vx]
          exact hs.proper y hy x hz
        rw [vo y hyx] at hy ⊢
        rw [vo z hzx]
        exact ht.proper y hy z hz
      · intro y hy
        by_cases hyx : y = x
        · subst y
          rw [vx] at hy ⊢
          exact hs.allowed x hy
        rw [vo y hyx] at hy ⊢
        exact ht.allowed y hy
    have hi' : Independent44.Indep G R :=
      fun y hy z hz hz' => hi y (mem_insert_of_mem hy) z hz (mem_insert_of_mem hz')
    have hoff' (y : V) (hy : y ∉ R) : v y = s y := by
      by_cases hyx : y = x
      · subst y
        exact vx
      · exact (vo y hyx).trans (hoff y (by simp [hyx, hy]))
    have hstep : Step G blank A v t :=
      ⟨ht, fun y => (he y).trans (ve y).symm, x, fun y hy => (vo y hy).symm⟩
    exact Relation.ReflTransGen.tail (ih hv ve hi' hoff') hstep

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Reach.valid
#print axioms PaperB.Redraw93.Reach.blank_eq
#print axioms PaperB.Redraw93.Reach.active_eq
#print axioms PaperB.Redraw93.Reach.trans
#print axioms PaperB.Redraw93.parallel_reach
