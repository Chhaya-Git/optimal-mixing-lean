module
public import EdgeLoss92

@[expose] public section

noncomputable section
namespace PaperB.Tables92
open Finset Real

/-- The tangent at r leaves additional room for the loads exceeding r+K. -/
private lemma heavy_tangent {r K : ℝ} (hr : 0 ≤ r) (hK : 2 ≤ K) (x : ℝ) :
    1 + r - x + (if r+K < x then (K-1)/(r+K)*x else 0) ≤ exp (r-x) := by
  split
  · rename_i hx
    have h : (K-1)/(r+K)*x ≤ x - (1+r) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < r+K)]
      linarith only [mul_le_mul_of_nonneg_left hx.le (by linarith : 0 ≤ 1+r)]
    linarith only [h, exp_pos (r-x)]
  · linarith only [add_one_le_exp (r-x)]

/-- When the mean load on C is at most r, the absence sum still pays
for the large loads after omitting one arbitrary letter. -/
theorem heavy_row {α : Type*} [DecidableEq α] (C : Finset α) (x : α → ℝ)
    {r K : ℝ} (hx : ∀ i ∈ C, 0 ≤ x i) (hr : 0 ≤ r) (hK : 2 ≤ K)
    (hs : (∑ i ∈ C, x i) ≤ C.card*r) (j : α) :
    exp (-r-1)*((K-1)/(r+K))*(∑ i ∈ C.filter (fun i => r+K < x i), x i) - 1 ≤
      ∑ i ∈ C.erase j, exp (-(x i)-1) := by
  have ht := sum_le_sum (s := C) (fun i _ => heavy_tangent hr hK (x i))
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_filter, ← mul_sum] at ht
  have hb : (K-1)/(r+K)*(∑ i ∈ C.filter (fun i => r+K < x i), x i) ≤
      ∑ i ∈ C, exp (r-x i) := by
    linarith only [ht, hs, Nat.cast_nonneg (α := ℝ) C.card]
  have he : exp (-r-1)*((K-1)/(r+K))*(∑ i ∈ C.filter (fun i => r+K < x i), x i) ≤
      ∑ i ∈ C, exp (-(x i)-1) := by
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← exp_add]
    congr 1
    ring
  by_cases hj : j ∈ C
  · have hj' : exp (-(x j)-1) ≤ 1 := exp_le_one_iff.mpr (by linarith [hx j hj])
    rw [sum_erase_eq_sub hj]
    exact sub_le_sub he hj'
  · rw [erase_eq_of_notMem hj]
    exact (sub_le_self _ zero_le_one).trans he

end PaperB.Tables92

#print axioms PaperB.Tables92.heavy_row
