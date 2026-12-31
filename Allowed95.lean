module
public import Proper94
public import Atom94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Penalty87

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {c t : V → C} {G : Network V} {blank : C} {A : V → Finset C}

/-- The condition on the original colouring when its component is
to be studied. An immovable site can have a singleton mask. -/
structure Admissible (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) : Prop where
  proper : ∀ y, c y ≠ blank → ∀ z ∈ G.nb y, c z ≠ c y
  allowed : ∀ y, c y ≠ blank → c y ∈ A y

theorem Admissible.list (h : Admissible G blank A c) {y : V} (hy : c y ≠ blank)
    (i : C) :
    i ∈ (actual G blank A c).legal y ↔
      i ∈ A y ∧ i ≠ blank ∧ ∀ z ∈ G.nb y, c z ≠ i := by
  simp only [actual,mem_insert,alternatives,mem_inter,candidates,mem_filter,
    required,mem_erase,mem_univ,and_true,notMem_empty,not_false_eq_true,true_implies]
  by_cases he : i = c y
  · subst i
    exact iff_of_true (Or.inl rfl) ⟨h.allowed y hy,hy,h.proper y hy⟩
  · simp only [he,false_or]
    tauto

theorem Admissible.same_list (h : Admissible G blank A c) (h' : Admissible G blank A t)
    {y : V} (hy : c y ≠ blank) (ht : t y ≠ blank)
    (he : ∀ z ∈ G.nb y, c z = t z) :
    (actual G blank A c).legal y = (actual G blank A t).legal y := by
  ext i
  rw [h.list hy,h'.list ht]
  exact and_congr_right' (and_congr_right' (forall_congr' fun z =>
    forall_congr' fun hz => by rw [he z hz]))

theorem flex_card (G : Network V) (blank : C) (A : V → Finset C)
    (c : V → C) (x : V) :
    x ∈ flexible G blank A c ↔ c x ≠ blank ∧ 2 ≤ ((actual G blank A c).legal x).card := by
  simp only [flexible,mem_filter,mem_active,actual_size,size,Nat.succ_le_succ_iff]
  exact and_congr_right' card_pos.symm

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Admissible.same_list
#print axioms PaperB.Redraw93.flex_card
