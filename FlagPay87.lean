module
public import Weight87

@[expose] public section

namespace PaperB.Penalty87
open Finset Real
variable {α : Type*} [DecidableEq α]

/-- Given the total counts and the flexible counts, the product of the
label weights vanishes on failed coverage. Otherwise it charges one
factor exp(-1) for each flexible singleton. -/
theorem flag_pay (R : Finset α) (N M : α → ℕ) :
    otherWeight (fun i => if M i = 1 then 1 - exp (-1) else 0) R N =
    (if ∀ i ∈ R, 0 < N i then
      exp (-(↑((R.filter (fun i => N i = 1 ∧ M i = 1)).card) : ℝ)) else 0) := by
  unfold otherWeight
  split
  · rename_i h
    calc
      _ = ∏ i ∈ R, if N i = 1 ∧ M i = 1 then exp (-1) else 1 := by
        apply prod_congr rfl
        intro i hi
        have hn := (h i hi).ne'
        by_cases hN : N i = 1 <;> by_cases hM : M i = 1 <;>
          simp [weight, hn, hN, hM]
      _ = _ := by
        rw [← prod_filter, prod_const, ← Real.exp_nat_mul]
        simp
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    rw [← mul_prod_erase R _ hi]
    simp [weight, Nat.eq_zero_of_le_zero hn]

/-- With zero penalties the product is exactly the coverage indicator. -/
theorem coverage_pay (R : Finset α) (N : α → ℕ) :
    otherWeight (fun _ => 0) R N = (if ∀ i ∈ R, 0 < N i then (1:ℝ) else 0) := by
  simpa using flag_pay R N (fun _ => 0)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.flag_pay
#print axioms PaperB.Penalty87.coverage_pay
