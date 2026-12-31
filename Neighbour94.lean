module
public import Agree94
public import Test94
public import Ball94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Penalty87

variable {V C : Type*} [Fintype C] [DecidableEq C]

def agrees (G : Network V) (s t : V → C) (x : V) : Prop :=
  s x = t x ∧ ∀ y ∈ G.nb x, s y = t y

variable {G : Network V} {s t : V → C} {x : V} {ℓ : ℝ}

theorem agrees.options (h : agrees G s t x) (blank : C) (A : V → Finset C) :
    alternatives G blank A s x = alternatives G blank A t x := by
  have ht : required s blank x = required t blank x := by simp [required,h.1]
  unfold alternatives candidates
  rw [ht]
  congr 1
  ext i
  simp only [mem_filter]
  exact and_congr_right' (forall_congr' fun y => forall_congr' fun hy => by rw [h.2 y hy])

variable [Fintype V]

theorem agrees.flex (h : agrees G s t x) (blank : C) (A : V → Finset C) :
    x ∈ flexible G blank A s ↔ x ∈ flexible G blank A t := by
  simp only [flexible,mem_filter,mem_active,canChange,h.options blank A,h.1]

theorem agrees.draw (h : agrees G s t x) (blank : C) (A : V → Finset C)
    (hl : 2 ≤ ℓ) (i : C) :
    ((actual G blank A s).draw hl x).p i = ((actual G blank A t).draw hl x).p i := by
  have he : (actual G blank A s).legal x = (actual G blank A t).legal x := by
    simp only [actual,h.1,h.options blank A]
  simp only [Lists.draw,Lists.weight,h.1,he,h.flex blank A]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.agrees.draw
