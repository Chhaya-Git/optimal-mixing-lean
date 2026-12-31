module
public import Damping119

@[expose] public section

/-! Elementary one-dimensional Gaussian sum on a grid. The range is arbitrary and the estimate has no logarithmic factor. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

theorem grid_tail119 {a : ℝ} (ha : 0 < a) (k : ℕ) :
    exp (-a * (k:ℝ)^2) ≤ (4 + 4/a) * (1/((k:ℝ)+1) - 1/((k:ℝ)+2)) := by
  have h₁ := add_one_le_exp (a * (k:ℝ)^2)
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  rw [neg_mul,exp_neg]
  have h₂ : (0:ℝ) < a*k^2 + 1 := by positivity
  rw [←one_div]
  refine (one_div_le_one_div_of_le h₂ h₁).trans ?_
  have h₃ : (0:ℝ) < (k:ℝ)+1 := by positivity
  have h₄ : (0:ℝ) < (k:ℝ)+2 := by positivity
  field_simp
  linarith only [sq_nonneg (a*k-1),sq_nonneg (a*k-2),ha,
    mul_nonneg ha.le (sq_nonneg ((k:ℝ)-1)),mul_nonneg ha.le (sq_nonneg (k:ℝ)),
    sq_nonneg (a*k),mul_nonneg ha.le hk]

theorem grid_sum119 {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∑ k ∈ range m, exp (-a * (k:ℝ)^2)) ≤ 4 + 4/a := by
  have ht (n : ℕ) : (∑ k ∈ range n, (1/((k:ℝ)+1) - 1/((k:ℝ)+2))) =
      1 - 1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
      ring
  have h := sum_le_sum (s:=range m) fun k _ => grid_tail119 ha k
  rw [←mul_sum,ht] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.grid_tail119
#print axioms PaperB.Overlap107.grid_sum119
