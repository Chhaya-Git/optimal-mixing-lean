module
public import Mixed86

@[expose] public section

namespace PaperB.Draw84
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem mixed_swap (z : ℝ) (a b : α → ℝ) (ws : List (α → ℝ))
    (S : Finset α) :
    mixed z (a :: b :: ws) S = mixed z (b :: a :: ws) S := by
  have h :
      (∑ i, ∑ j, a i * (b j * mixed z ws ((S.erase i).erase j))) =
      ∑ j, ∑ i, b j * (a i * mixed z ws ((S.erase j).erase i)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [Finset.erase_right_comm, mul_left_comm]
  simp only [mixed, mul_add, sum_add_distrib, mul_sum, mul_left_comm (1 - z)]
  rw [h]
  simp only [add_assoc]
  exact congrArg (_ + ·) (add_left_comm _ _ _)

/-- Reordering the independent trials preserves the probability of coverage. -/
theorem mixed_perm (z : ℝ) {ws us : List (α → ℝ)} (h : List.Perm ws us)
    (S : Finset α) : mixed z ws S = mixed z us S := by
  induction h generalizing S with
  | nil => rfl
  | cons a _ ih => simp only [mixed, ih]
  | swap a b ws => exact mixed_swap z _ _ ws S
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)

#print axioms PaperB.Draw84.mixed_perm
end PaperB.Draw84
