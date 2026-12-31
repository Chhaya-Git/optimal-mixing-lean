module
public import FactorSubset111
public import Patterns111
public import SubBudget111

@[expose] public section

/-! At independence, the logarithmic derivative is a covariance of
singleton ratios. Ratios outside the required sets vanish identically. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q : ℕ} {t : Cell q → ℝ}

theorem initial_subset_cov111 (d : ℕ) (I J : Finset (Fin q)) (ht : Law t) :
    subsetSlope111 (d+1) I J t 0 = ((d:ℝ)+1) *
      cov111 t (singletonRatio111 d I (lineRow t)) (singletonRatio111 d J (lineCol t)) := by
  rw [subsetSlope111,slope_pattern111 ht,mix111_zero,mul_div_assoc,pattern_ratio_cov111]

theorem abs_initial_subset111 (d : ℕ) (I J : Finset (Fin q)) (ht : Law t) (v w : ℝ) :
    |subsetSlope111 (d+1) I J t 0| ≤ ((d:ℝ)+1)/2 *
      (err111 (lineRow t) (singletonRatio111 d I (lineRow t)) v +
       err111 (lineCol t) (singletonRatio111 d J (lineCol t)) w) := by
  rw [subsetSlope111,slope_pattern111 ht,mix111_zero,mul_div_assoc,abs_mul,
    abs_of_nonneg (show 0 ≤ (d:ℝ)+1 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pattern_bound111 d I J ht v w)
    (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem singleton_outside111 (d : ℕ) (p : Fin q → ℝ) {I : Finset (Fin q)}
    {i : Fin q} (hi : i ∉ I) : singletonRatio111 d I p i = 0 := by
  have h (w : Fin d → Fin q) : lack111 I w ≠ {i} := by
    intro he
    have hm : i ∈ lack111 I w := by rw [he]; simp
    exact hi (mem_filter.mp hm).1
  simp [singletonRatio111,singletonLine111,chance,wordWeight,h]

/-- The error on the omitted names is their total probability mass
times the square of the chosen centring constant. -/
theorem split_err111 (d : ℕ) (I : Finset (Fin q)) (p : Fin q → ℝ) (v : ℝ) :
    err111 p (singletonRatio111 d I p) v =
      (∑ i ∈ I, p i * (singletonRatio111 d I p i - v)^2) + (∑ i ∈ Iᶜ, p i) * v^2 := by
  rw [err111,←sum_add_sum_compl I,sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [singleton_outside111 d p (mem_compl.mp hi),zero_sub,neg_sq]

theorem weighted_err111 (d : ℕ) (I : Finset (Fin q)) {p : Fin q → ℝ}
    (hp : Law p) {v L B : ℝ} (m : Fin q → ℝ)
    (hg : ∀ i ∈ I, |singletonRatio111 d I p i - v| ≤ L * |m i|)
    (hb : ∑ i ∈ Iᶜ, p i ≤ B) :
    err111 p (singletonRatio111 d I p) v ≤ L^2 * (∑ i ∈ I, p i * (m i)^2) + B * v^2 := by
  rw [split_err111,mul_sum]
  refine add_le_add (sum_le_sum fun i hi => ?_) (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have h := pow_le_pow_left₀ (abs_nonneg _) (hg i hi) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (hp.nn i)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.initial_subset_cov111
#print axioms PaperB.Overlap107.abs_initial_subset111
#print axioms PaperB.Overlap107.singleton_outside111
#print axioms PaperB.Overlap107.split_err111
#print axioms PaperB.Overlap107.weighted_err111
