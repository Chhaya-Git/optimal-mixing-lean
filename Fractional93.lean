module
public import UpperX50

@[expose] public section

namespace PaperB.Redraw93
open Finset

/-- A bound for all sets extends to fractional weights by keeping only
the positive differences from the linear term. -/
theorem fractional {V : Type*} [Fintype V] (a p : V → ℝ)
    (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1) {b t : ℝ}
    (h : ∀ T : Finset V, (∑ y ∈ T, a y) ≤ b*(T.card:ℝ) + t) :
    (∑ y, a y*p y) ≤ b*(∑ y, p y) + t := by
  let T : Finset V := univ.filter (fun y => b < a y)
  have h₁ : (∑ y, (a y-b)*p y) ≤ ∑ y ∈ T, (a y-b) := by
    unfold T
    rw [sum_filter]
    apply sum_le_sum
    intro y _
    split
    · rename_i hy
      exact mul_le_of_le_one_right (sub_nonneg.mpr hy.le) (hp y).2
    · rename_i hy
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hy)) (hp y).1
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h₁
  linarith only [h₁, h T]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.fractional
