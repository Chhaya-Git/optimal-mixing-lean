module
public import Main131

@[expose] public section

/-! Explicit logarithmic Taylor bounds on the interval [-1/2,1/2]. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset

private theorem remainder132 {x : ℝ} (hx : |x| ≤ 1/2) (n : ℕ) :
    |(∑ i ∈ range n, (-x)^(i+1) / ((i:ℝ)+1)) + log (1+x)| ≤ 2*|x|^(n+1) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg]; linarith only [hx]) n
  rw [sub_neg_eq_add,abs_neg] at h
  apply h.trans
  rw [div_le_iff₀ (by linarith only [hx] : 0 < 1-|x|)]
  linarith only [mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg x) (n+1))]

theorem taylor132 {x : ℝ} (hx : |x| ≤ 1/2) :
    |(1+x)*Real.log (1+x) - x - x^2/2| ≤ 10*|x|^3 := by
  have h := remainder132 hx 2
  norm_num [sum_range_succ] at h
  have h₁ : |1+x| ≤ 2 := (abs_add_le 1 x).trans (by rw [abs_one]; linarith only [hx])
  rw [show (1+x)*log (1+x) - x - x^2/2 =
      (1+x)*(-x+x^2/2+log (1+x)) - x^3/2 by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := mul_le_mul h₁ h (abs_nonneg _) (by norm_num)
  linarith only [hp,pow_nonneg (abs_nonneg x) 3]

theorem log_bound132 {x : ℝ} (hx : |x| ≤ 1/2) : |Real.log (1+x)| ≤ 4*|x| := by
  have h := remainder132 hx 0
  simp only [range_zero,sum_empty,zero_add,pow_one] at h
  linarith only [h,abs_nonneg x]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.taylor132
#print axioms PaperB.Overlap107.log_bound132
