module
public import LineRef107
public import Main107

@[expose] public section

/-! Average over the source, using both uniform marginals of x. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

theorem mean_ref (H : Balanced x) (hq : (4:ℝ) ≤ q) :
    (∑ a, cell x a * Mzero a (ref x a)) ≤ 8 * dev x / q := by
  let U (i j : Fin q) := (R x i j - 1/(q:ℝ))^2
  have col : (∑ i, ∑ j, x i j * (4 * ∑ k, U k j)) = 1/(q:ℝ) * (4*dev x) := by
    rw [sum_comm]
    simp only [←sum_mul,H.col,←mul_sum]
    rw [sum_comm (f:=fun j k => U k j)]
    rfl
  have row : (∑ i, ∑ j, x i j * (4 * ∑ k, U i k)) = 1/(q:ℝ) * (4*dev x) := by
    simp only [←sum_mul,H.row,←mul_sum]
    rfl
  refine (sum_le_sum (s:=univ) fun a _ =>
    mul_le_mul_of_nonneg_left (mzero_ref H hq a) ((cell_law H).nn a)).trans ?_
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, x i j * (4*(∑ k, U k j) + 4*(∑ k, U i k))) ≤ _
  simp only [mul_add,sum_add_distrib,col,row]
  exact le_of_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mean_ref

