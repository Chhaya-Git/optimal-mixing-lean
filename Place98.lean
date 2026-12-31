module
public import Replace97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93

variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s : V → C} {blank b : C} {S T : Finset V}

/-- Once b has been cleared from S, give it to the independent target
set T. Only neighbours outside S can still obstruct the placement. -/
theorem place98 (hs : Admissible G blank A s) (hb : b ≠ blank)
    (ht : T ⊆ S) (hlive : ∀ x ∈ S, s x ≠ blank)
    (hi : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ T)
    (hfree : ∀ x ∈ S, s x ≠ b)
    (hban : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ S → s y ≠ b)
    (ha : ∀ x ∈ T, b ∈ A x) :
    ∃ v, Reach G blank A s v ∧ (∀ x ∈ T, v x = b) ∧ (∀ x ∉ T, v x = s x) := by
  let t : V → C := fun _ => b
  have ho : Order G blank A s t T (fun _ => 0) := by
    refine ⟨fun x hx => hlive x (ht hx), fun _ _ => hb, ha, ?_, ?_⟩
    · exact fun x hx y hy hyt => False.elim (hi x hx y hy hyt)
    · intro x hx y hy he
      by_cases hys : y ∈ S
      · exact False.elim (hfree y hys he)
      · exact False.elim (hban x hx y hy hys he)
  have hoff : ∀ x ∉ T, patch s t T x = s x := fun x hx => ite_eq_right hx
  exact ⟨patch s t T, parallel_reach hs (ho.valid hs) ho.ext T hi hoff,
    fun x hx => ite_eq_left hx, hoff⟩

/-- Clearing followed by placement gives exactly T as the b-colour
class inside S and preserves the prescribed assignment outside S. -/
theorem clear_then_place98 (hs : Admissible G blank A s) (hb : b ≠ blank)
    (ht : T ⊆ S) (hlive : ∀ x ∈ S, s x ≠ blank)
    (hi : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ T)
    (hban : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ S → s y ≠ b)
    (ha : ∀ x ∈ T, b ∈ A x)
    (hclear : ∃ z, Reach G blank A s z ∧ (∀ x ∈ S, z x ≠ b) ∧ (∀ x ∉ S, z x = s x)) :
    ∃ v, Reach G blank A s v ∧ (∀ x ∈ T, v x = b) ∧
      (∀ x ∈ S \ T, v x ≠ b) ∧ (∀ x ∉ S, v x = s x) := by
  obtain ⟨z,hz,hfree,hoff⟩ := hclear
  have hl : ∀ x ∈ S, z x ≠ blank := fun x hx => mt (hz.blank_eq x).mp (hlive x hx)
  have hban' : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ S → z y ≠ b := by
    intro x hx y hy hys
    rw [hoff y hys]
    exact hban x hx y hy hys
  obtain ⟨v,hv,hin,hout⟩ := place98 (hz.valid hs) hb ht hl hi hfree hban' ha
  refine ⟨v,hz.trans hv,hin,?_,?_⟩
  · intro x hx
    obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
    rw [hout x hxt]
    exact hfree x hxs
  · exact fun x hx => (hout x (mt (@ht x) hx)).trans (hoff x hx)

end PaperB.Clear97

#print axioms PaperB.Clear97.place98
#print axioms PaperB.Clear97.clear_then_place98
