module
public import Interpret94
public import Support94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87 Tables92

variable {V C : Type*} [Fintype C] [DecidableEq C]

/-- A is the additional list restriction. At an immovable site take
the empty set. The current colour is always allowed. -/
def alternatives (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) :=
  (candidates G s blank ∅ x) ∩ A x

def size (G : Network V) (blank : C) (A : V → Finset C) (s : V → C) (x : V) :=
  (alternatives G blank A s x).card + 1

def canChange (G : Network V) (blank : C) (A : V → Finset C) (s : V → C) (x : V) :=
  (alternatives G blank A s x).Nonempty

theorem full_size (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) (ha : A x = univ) :
    size G blank A s x = missing G s blank x + 1 := by
  rw [size,alternatives,ha,inter_univ,empty_test]

theorem full_move (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) (ha : A x = univ) :
    canChange G blank A s x ↔ ∃ i ∈ required s blank x, ∀ y ∈ G.nb x, s y ≠ i := by
  simp [canChange,alternatives,ha,candidates,Finset.Nonempty]

variable [Fintype V]

def active (c : V → C) (blank : C) := (exterior c blank)ᶜ

def flexible (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) :=
  (active c blank).filter (canChange G blank A c)

omit [Fintype C] in
theorem mem_active {c : V → C} {blank : C} {x : V} :
    x ∈ active c blank ↔ c x ≠ blank := by simp [active,exterior]

theorem flex_inside (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) :
    ∀ x ∈ flexible G blank A c, c x ≠ blank :=
  fun _ hx => mem_active.mp (mem_filter.mp hx).1

theorem flex_outside (G : Network V) (blank : C) (A : V → Finset C) (c : V → C)
    (Z : Finset V) (ha : ∀ x ∉ Z, A x = univ) :
    ∀ x ∉ Z, x ∈ flexible G blank A c ↔ movable G c blank Z x := by
  intro x hx
  simp only [flexible,mem_filter,mem_active,full_move _ _ _ _ x (ha x hx),
    movable,hx,not_false_eq_true,true_and]

def actual (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) :
    Lists c (flexible G blank A c) where
  legal x := insert (c x) (alternatives G blank A c x)
  current x := mem_insert_self _ _
  flexible x hx := by
    have hn : c x ∉ alternatives G blank A c x := by
      simp [alternatives,candidates,required]
    rw [card_insert_of_notMem hn]
    exact Nat.succ_le_succ (card_pos.mpr (mem_filter.mp hx).2)

theorem actual_size (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) (x : V) :
    ((actual G blank A c).legal x).card = size G blank A c x := by
  have hn : c x ∉ alternatives G blank A c x := by simp [alternatives,candidates,required]
  exact card_insert_of_notMem hn

end PaperB.Redraw93
#print axioms PaperB.Redraw93.actual
#print axioms PaperB.Redraw93.flex_outside
