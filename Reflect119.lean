module
public import Smooth119
public import Arc119

@[expose] public section

/-! Control the contribution of both ends of the grid by a single telescoping sum. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {m n K : ℕ} {b : ℝ}

theorem reflect119 (m : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i : Fin m, f (min i.val (m-i.val))) ≤ 2 * ∑ j ∈ range (m+1), f j := by
  have h (i : ℕ) : f (min i (m-i)) ≤ f i + f (m-i) := by
    rcases le_total i (m-i) with hi|hi
    · rw [min_eq_left hi]
      exact le_add_of_nonneg_right (hf _)
    rw [min_eq_right hi]
    exact le_add_of_nonneg_left (hf _)
  rw [Fin.sum_univ_eq_sum_range (fun j => f (min j (m-j))),two_mul]
  refine (sum_le_sum (s:=range m) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_range_succ]
    exact le_add_of_nonneg_right (hf _)
  have he := sum_range_reflect f (m+1)
  rw [Nat.add_sub_cancel] at he
  rw [←he,sum_range_succ]
  exact le_add_of_nonneg_right (hf _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reflect119
