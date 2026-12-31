module
public import Draw84

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The probability of covering every member of S, with one possibly
different vector of name probabilities per independent trial.
The remaining probability 1 - z is the probability of a blank. -/
def mixed (z : ℝ) : List (α → ℝ) → Finset α → ℝ
  | [], S => if S = ∅ then 1 else 0
  | w :: ws, S => (1-z) * mixed z ws S +
      ∑ i, w i * mixed z ws (S.erase i)

end PaperB.Draw84
