module
public import Moves91
public import Setup91

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

/-- The union over the partial colouring and the chosen flexible flag set.
The exceptional set is not part of the data in this event. -/
def counted (d Q m : ℕ) (ℓ C₀ B z : ℝ) (blank : α) (G : Network V) : Prop :=
  ∃ c F, Admissible Q m ℓ C₀ B z c blank F ∧
    truncatedEvent d c blank F (firstSize c blank F z) (2*B*F.card) ℓ G

/-- If there are few moves, use an empty flag set and pay for all moves
from the exception budget. Otherwise keep the actual moves as the flags. -/
theorem counted_of_moves {d Q m : ℕ} {ℓ C₀ B z : ℝ}
    (G : Network V) (c : V → α) (blank : α) (F Z : Finset V)
    (spec : Centred45.residual G d)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    (hf : ∀ x ∉ Z, x ∈ F ↔ movable G c blank Z x)
    (inside : ∀ x ∈ F, c x ≠ blank)
    (_hB : 0 ≤ B) (hl : 0 ≤ ℓ)
    (outside : fractionOf (exterior c blank) ≤ C₀/ℓ)
    (deficit : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank))
    (hz : (Z.card : ℝ) ≤ z)
    (enough : 4/5*(Fintype.card V:ℝ) ≤ (Fintype.card V:ℝ) - (exterior c blank).card - z)
    (bad : (Z.card : ℝ) + F.card ≤ z ∨
      (4/5*(Fintype.card V:ℝ) ≤ testedSize c blank F B z ∧
        (∑ x ∈ blockedSites c blank F Z,
          min (released G c F (required c blank) x : ℝ) ℓ) ≤ 2*B*F.card*ℓ)) :
    counted d Q m ℓ C₀ B z blank G := by
  rcases bad with hsmall | ⟨ht,hs⟩
  · refine ⟨c,∅,⟨by simp, outside, deficit, ?_⟩, ?_⟩
    · simpa [testedSize, firstSize] using enough
    · simpa [firstSize] using
        truncated_of_few_moves d G c blank F Z spec proper hf hsmall hl
  · exact ⟨c,F,⟨inside,outside,deficit,ht⟩,
      truncated_of_moves d G c blank F Z spec proper hf hz hs⟩

end PaperB.Penalty87

#print axioms PaperB.Penalty87.counted_of_moves
