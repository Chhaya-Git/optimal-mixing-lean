module
public import EdgeLoss92

@[expose] public section

namespace PaperB.Tables92
open Real Finset

/-- On light colours the occupancy exponent has a common lower bound.
Excluding the source colour removes at most r+K units of flexible mass. -/
theorem light_row {α : Type*} [DecidableEq α] (C : Finset α) (x u : α → ℝ)
    (hu : ∀ i ∈ C, 0 ≤ u i) (hx : ∀ i ∈ C, u i ≤ x i)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 2 ≤ K) (j : α) :
    exp (-r-K-1)*((∑ i ∈ C.filter (fun i => x i ≤ r+K), u i)-(r+K)) ≤
      ∑ i ∈ C.erase j, u i*exp (-(x i)-1) := by
  let L := C.filter (fun i => x i ≤ r+K)
  have hsub : L.erase j ⊆ C.erase j := erase_subset_erase j (filter_subset _ _)
  have hmass : (∑ i ∈ L, u i) - (r+K) ≤ ∑ i ∈ L.erase j, u i := by
    by_cases h : j ∈ L
    · have hj := mem_filter.mp h
      rw [← add_sum_erase L u h]
      linarith only [hx j hj.1, hj.2]
    · rw [erase_eq_of_notMem h]
      linarith only [hr,hK]
  refine (mul_le_mul_of_nonneg_left hmass (exp_pos _).le).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ =>
    mul_nonneg (hu i (mem_of_mem_erase hi)) (exp_pos _).le))
  apply sum_le_sum
  intro i hi
  have hi' := mem_filter.mp (mem_of_mem_erase hi)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hu i hi'.1)
  exact exp_le_exp.mpr (by linarith only [hi'.2])

end PaperB.Tables92
#print axioms PaperB.Tables92.light_row
