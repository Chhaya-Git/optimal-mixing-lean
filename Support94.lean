module
public import Kernel94
public import Retain94

@[expose] public section

namespace PaperB.Redraw93
open Finset

/-- Both the retained current colour and every possible fresh colour
belong to the specified list. -/
theorem Lists.support {V C : Type*} [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {ℓ : ℝ} (D : Lists c F)
    (hl : 2 ≤ ℓ) (y : V) (i : C) (h : (D.draw hl y).p i ≠ 0) :
    i ∈ D.legal y := by
  by_contra hn
  have hi : i ≠ c y := by rintro rfl; exact hn (D.current y)
  exact h (by simp [draw, weight, hi, hn])

/-- Retained sites form an independent set, so any simultaneous choice
from their legal lists preserves properness and the set of blank sites. -/
theorem Lists.legal_result {V C : Type*} {c : V → C} {F : Finset V}
    (D : Lists c F) (G : Network V) (blank : C)
    (hc : ∀ y, c y ≠ blank → ∀ z ∈ G.nb y, c z ≠ c y)
    (hs : ∀ y ∈ F, ∀ i ∈ D.legal y, i ≠ blank ∧ ∀ z ∈ G.nb y, c z ≠ i)
    (x : V) (t : V → C) (hoff : ∀ y ∉ retained G F x, t y = c y)
    (hon : ∀ y ∈ retained G F x, t y ∈ D.legal y) :
    (∀ y, t y ≠ blank → ∀ z ∈ G.nb y, t z ≠ t y) ∧
    (∀ y, t y = blank ↔ c y = blank) ∧
    (∀ y ∈ retained G F x, ∀ z ∈ G.nb y, t z = c z) := by
  have fixed : ∀ y ∈ retained G F x, ∀ z ∈ G.nb y, t z = c z :=
    fun y hy z hz => hoff z (retained_indep G F x y hy z hz)
  have fresh (y : V) (hy : y ∈ retained G F x) :=
    hs y (retained_flex G F x hy) (t y) (hon y hy)
  have good (y : V) (hy : y ∈ retained G F x) (z : V) (hz : z ∈ G.nb y) :
      t z ≠ t y := by
    rw [fixed y hy z hz]
    exact (fresh y hy).2 z hz
  refine ⟨?_, ?_, fixed⟩
  · intro y hblank z hz
    by_cases hy : y ∈ retained G F x
    · exact good y hy z hz
    by_cases hz' : z ∈ retained G F x
    · exact Ne.symm (good z hz' y ((G.sym y z).mp hz))
    rw [hoff y hy] at hblank ⊢
    rw [hoff z hz']
    exact hc y hblank z hz
  · intro y
    by_cases hy : y ∈ retained G F x
    · have hcur := hs y (retained_flex G F x hy) (c y) (D.current y)
      simp [(fresh y hy).1, hcur.1]
    · rw [hoff y hy]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.Lists.support
#print axioms PaperB.Redraw93.Lists.legal_result
