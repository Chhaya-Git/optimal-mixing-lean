module
public import Words89
public import Product88

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset Real

variable {α : Type*} [DecidableEq α] {d : ℕ}

/-- The score is zero unless the word covers the required set. Each
required letter occurring exactly once and flexibly costs a factor e⁻¹. -/
def wordScore (R : Finset α) (w : Fin d → α × Bool) : ℝ :=
  if ∀ i ∈ R, 0 < wordTotal 0 w i then
    exp (-(↑((R.filter (fun i =>
      wordTotal 0 w i = 1 ∧ wordFlexible 0 w i = 1)).card) : ℝ))
  else 0

theorem wordScore_nonneg (R : Finset α) (w : Fin d → α × Bool) :
    0 ≤ wordScore R w := by
  unfold wordScore
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem wordScore_le_one (R : Finset α) (w : Fin d → α × Bool) :
    wordScore R w ≤ 1 := by
  unfold wordScore
  split
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  · exact zero_le_one

/-- The independent word test has exactly the mean used in the row estimate. -/
theorem wordScore_expect [Fintype α] (p u : α → ℝ) (d : ℕ) (R : Finset α) :
    DrawO50.E (markedProb p u) (wordScore (d := d) R) = tiltedHit p u d R := by
  unfold tiltedHit
  rw [marked_eq_word]
  congr 1
  funext w
  unfold wordScore
  split_ifs <;> rfl

end PaperB.Penalty87

#print axioms PaperB.Penalty87.wordScore_nonneg
#print axioms PaperB.Penalty87.wordScore_le_one
#print axioms PaperB.Penalty87.wordScore_expect
