module
public import PoissonRows109
public import EqualBonf108
public import Author109

@[expose] public section

/-! The probability of avoiding a column and covering the required rows.
Deletion gives a normalised law, but the means of the unnormalised
surviving rows suffice in the lower bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real PaperB.OneColumn
set_option maxHeartbeats 1400000
variable {q d : ℕ} {t : Cell q → ℝ} {R B : Finset (Fin q)} {m u : ℝ}

theorem poisson_deleted (ht : Law t) (hz : 0 < survive t B) (d : ℕ)
    (R : Finset (Fin q)) (hm : 0 ≤ m) (hu : 0 ≤ u) :
    survive t B ^ d * (∏ k ∈ R, hit (m*lineRow (deleted t B) k)) -
      exp (m*(exp u-1)-u*d) ≤
    chance (d:=d) (fun z => rowEvent R 0 z ∧ missCols B z) t := by
  have he := poisson_rows (deleted_law ht hz) d R hm hu
  simp only [neg_mul] at he
  unfold hit
  rw [chance_delete _ hz]
  have h₁ : survive t B ≤ 1 :=
    sub_le_self _ (sum_nonneg fun j _ => sum_nonneg fun _ _ => ht.nn _)
  have h₂ := pow_le_one₀ hz.le h₁ (n:=d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hz.le d))
  rw [mul_sub (survive t B ^ d)]
  exact sub_le_sub le_rfl (mul_le_of_le_one_left (exp_pos _).le h₂)

theorem deleted_line_one (t : Cell q → ℝ) (j k : Fin q) :
    lineRow (deleted t {j}) k = (lineRow t k - t (k,j))/survive t {j} := by
  have he : lineRow t k - t (k,j) = ∑ i ∈ univ.erase j, t (k,i) := by
    rw [sum_erase_eq_sub (mem_univ _)]
    rfl
  have hz : deleted t {j} (k,j) = 0 := by simp [deleted]
  rw [he,sum_div,lineRow,←sum_erase_add _ _ (mem_univ j),hz,add_zero]
  refine sum_congr rfl fun i hi => ?_
  simp [deleted,(mem_erase.mp hi).1]

theorem remaining_nn (ht : Law t) (j k : Fin q) : 0 ≤ lineRow t k - t (k,j) :=
  sub_nonneg.mpr (single_le_sum (f:=fun i => t (k,i)) (fun _ _ => ht.nn _) (mem_univ j))

theorem poisson_column (ht : Law t) {j : Fin q} (hz : 0 < survive t {j}) (d : ℕ)
    (R : Finset (Fin q)) (hm : 0 ≤ m) (hu : 0 ≤ u) :
    survive t {j} ^ d * (∏ k ∈ R, hit (m*(lineRow t k-t (k,j)))) -
      exp (m*(exp u-1)-u*d) ≤
    chance (d:=d) (fun z => rowEvent R 0 z ∧ missCols {j} z) t := by
  refine le_trans ?_ (poisson_deleted ht hz d R hm hu)
  refine sub_le_sub ?_ le_rfl
  have h₁ : survive t {j} ≤ 1 :=
    sub_le_self _ (sum_nonneg fun l _ => sum_nonneg fun _ _ => ht.nn _)
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ =>
    nonnegative (mul_nonneg hm (remaining_nn ht j k))) ?_) (pow_nonneg hz.le d)
  intro k _
  rw [deleted_line_one]
  unfold hit
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ hm
  exact (le_div_iff₀ hz).mpr (mul_le_of_le_one_right (remaining_nn ht j k) h₁)

/-- Comparison input for OneColumn.one_missing, with thinning factor w. -/
theorem poisson_delete {q d : ℕ} {t : Cell q → ℝ} {i j : Fin q}
    (ht : Law t) (hj : j ≠ i) (hz : 0 < survive t {j})
    {w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) :
    survive t {j} ^ d *
      (hit (w*((d:ℝ)*offRow t j)) *
        ∏ k ∈ (univ.erase i).erase j, hit ((w*d)*(lineRow t k-t (k,j)))) -
      exp ((w*d)*(exp u-1)-u*d) ≤
    chance (d:=d) (rowsWithout i {j}) t := by
  have he := poisson_column ht hz d (univ.erase i) (mul_nonneg hw (Nat.cast_nonneg d)) hu
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hj,mem_univ j⟩)] at he
  rw [← mul_assoc w (d:ℝ) (offRow t j)]
  exact he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.poisson_deleted
#print axioms PaperB.Overlap107.deleted_line_one
#print axioms PaperB.Overlap107.poisson_column
#print axioms PaperB.Overlap107.poisson_delete
