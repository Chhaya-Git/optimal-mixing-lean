module
public import Retain94

@[expose] public section

open scoped Classical
namespace PaperB.Redraw93
open Finset

/-- In the second moment, only pairs with the second index in N x
can contribute. The neighbourhood relation need not be symmetric. -/
theorem local_second {Ω I : Type*} [Fintype Ω] (S : Finset I) (R : I → Ω → ℝ)
    (N : I → Finset I) {b : ℝ} (hn : ∀ x ∈ S, ((N x).card : ℝ) ≤ b)
    (hr : ∀ x ∈ S, ∀ s, |R x s| ≤ 1)
    (ho : ∀ x ∈ S, ∀ y ∈ S, y ∉ N x → ∑ s, R x s * R y s = 0) :
    (∑ s, (∑ x ∈ S, R x s)^2) ≤ S.card*b*Fintype.card Ω := by
  have pair (x : I) (hx : x ∈ S) (y : I) (hy : y ∈ S) :
      (∑ s, R x s * R y s) ≤ if y ∈ N x then (Fintype.card Ω : ℝ) else 0 := by
    split
    · calc
        _ ≤ ∑ _ : Ω, (1 : ℝ) := by
          apply sum_le_sum
          intro s _
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact (mul_le_mul (hr x hx s) (hr y hy s) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        _ = _ := by simp
    · rename_i h
      exact (ho x hx y hy h).le
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S, b * (Fintype.card Ω : ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      apply (sum_le_sum (pair x hx)).trans
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hsub : (S.filter fun y => y ∈ N x) ⊆ N x := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card hsub)).trans (hn x hx)) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.local_second
