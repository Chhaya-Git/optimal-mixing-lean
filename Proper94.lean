module
public import State94

@[expose] public section

open scoped Classical
namespace PaperB.Redraw93
open Finset Penalty87

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

/-- Both the current colour and every candidate in the restricted list
are active colours avoided by the previous neighbours. -/
theorem actual_legal (G : Network V) (blank : C) (A : V → Finset C) (c : V → C)
    (hc : ∀ y, c y ≠ blank → ∀ z ∈ G.nb y, c z ≠ c y) :
    ∀ y ∈ flexible G blank A c, ∀ i ∈ (actual G blank A c).legal y,
      i ≠ blank ∧ ∀ z ∈ G.nb y, c z ≠ i := by
  intro y hy i hi
  rcases mem_insert.mp hi with he | ha
  · subst i
    have h := flex_inside G blank A c y hy
    exact ⟨h, hc y h⟩
  · simp only [alternatives, candidates, required, mem_inter, mem_filter, mem_erase] at ha
    exact ⟨ha.1.1.2.1, fun z h => ha.1.2 z h (notMem_empty _)⟩

/-- A valid outcome of the simultaneous redraw centred at x. -/
def Good (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) (x : V)
    (t : V → C) : Prop :=
  (∀ y, t y ≠ blank → ∀ z ∈ G.nb y, t z ≠ t y) ∧
  exterior t blank = exterior c blank ∧
  (∀ y ∉ retained G (flexible G blank A c) x, t y = c y) ∧
  (∀ y ∈ retained G (flexible G blank A c) x, t y ∈ (actual G blank A c).legal y)

theorem kernel_legal (G : Network V) (blank : C) (A : V → Finset C) (c : V → C)
    (hc : ∀ y, c y ≠ blank → ∀ z ∈ G.nb y, c z ≠ c y)
    {ℓ : ℝ} (hl : 2 ≤ ℓ) (x : V) :
    (actual G blank A c).kernel G hl x (fun t => Rare44.ind (Good G blank A c x t)) = 1 := by
  let D := actual G blank A c
  let R := retained G (flexible G blank A c) x
  refine (average_supported (D.draw hl) D.legal (D.support hl) R.toList c _
    (fun _ => 1) ?_).trans (average_const _ _ _ _)
  intro t hoff hon
  simp only [mem_toList] at hoff hon
  obtain ⟨hproper, hblank, _⟩ :=
    D.legal_result G blank hc (actual_legal G blank A c hc) x t hoff hon
  refine Rare44.ind_pos ⟨hproper, ?_, hoff, hon⟩
  ext y
  simp [exterior, hblank y]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.actual_legal
#print axioms PaperB.Redraw93.kernel_legal
