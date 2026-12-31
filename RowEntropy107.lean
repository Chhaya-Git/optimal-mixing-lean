module
public import Cells107
public import Matched107
public import Unmatched107

@[expose] public section

/-! Each unmatched row earns the cellwise bonus in every selected tiny
column. No relabelling of a matched row is needed for this estimate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1200000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}

def info (x : Fin q → Fin q → ℝ) :=
  2*log (q:ℝ) + ∑ i, ∑ j, x i j * log (x i j)

private theorem row_sum (H : Balanced x) (i : Fin q) : ∑ j, R x i j = 1 := by
  unfold R
  rw [← mul_sum,H.row,mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]

theorem row_info (H : Balanced x) (i : Fin q) :
    log q + ∑ j, R x i j * log (R x i j) =
      2 * log q + (q:ℝ) * ∑ j, x i j * log (x i j) := by
  have hq : (q:ℝ) ≠ 0 := by linarith only [size H]
  have he (j : Fin q) : R x i j * log (R x i j) =
      R x i j * log q + (q:ℝ) * (x i j * log (x i j)) := by
    unfold R
    by_cases hj : x i j = 0
    · simp [hj]
    rw [log_mul hq hj]
    ring
  simp only [he,sum_add_distrib,←sum_mul,←mul_sum,row_sum H]
  ring

theorem row_unmatched (H : Balanced x) (hq : (100:ℝ) ≤ q) (hl : 1000 ≤ log (q:ℝ))
    (i : Fin q) (hi : i ∉ J x) (T : Finset (Fin q)) :
    log q * rowS x i + ((T.filter (tiny x i)).card : ℝ) * (1/(100*(q:ℝ))) ≤
      log q + ∑ j, R x i j * log (R x i j) := by
  have hq' : (q:ℝ) ≠ 0 := by linarith only [size H]
  have hu (j : Fin q) : R x i j ≤ 99 / 100 :=
    (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,⟨j,h⟩⟩))).le
  have hn (j : Fin q) : 0 ≤ R x i j := mul_nonneg (Nat.cast_nonneg _) (H.nn i j)
  have hc (j : Fin q) :
      log q*(R x i j - 1/q)^2 + (if tiny x i j then 1/(100*(q:ℝ)) else 0) ≤
        R x i j*log (R x i j) + R x i j*log q - R x i j + 1/q := by
    have hc := unmatched_cell hq hl (hn j) (hu j)
    by_cases h : R x i j ≤ 1 / (2 * (q:ℝ)) <;> simpa only [tiny,h,ite_true,ite_false] using hc
  have hh := sum_le_sum (s:=univ) fun j _ => hc j
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,row_sum H,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hq'] at hh
  have hT : ((T.filter (tiny x i)).card : ℝ) * (1/(100*(q:ℝ))) ≤
      ∑ j, if tiny x i j then 1/(100*(q:ℝ)) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ T)))) (by positivity)
  unfold rowS
  linarith only [hh,hT]

private theorem row_bound (H : Balanced x) (hq : (100:ℝ) ≤ q) (hl : 1000 ≤ log (q:ℝ))
    (i : Fin q) :
    (log q - 2/Real.sqrt q) * rowS x i +
      (if i ∈ (J x)ᶜ then (((J x).filter (tiny x i)).card : ℝ) * (1/(100*(q:ℝ))) else 0) ≤
      2*log q + (q:ℝ)*∑ j, x i j*log (x i j) := by
  rw [←row_info H]
  split
  · rename_i hi
    have h : 0 ≤ rowS x i := sum_nonneg fun _ _ => sq_nonneg _
    exact (add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) h) le_rfl).trans
      (row_unmatched H hq hl i (mem_compl.mp hi) (J x))
  · rename_i hi
    have hj : i ∈ J x := by simpa only [mem_compl,not_not] using hi
    rw [add_zero]
    exact matched_row hq (R x i) (fun j => mul_nonneg (Nat.cast_nonneg _) (H.nn i j))
      (row_sum H i) (mem_filter.mp hj).2

theorem row_overlap (H : Balanced x) (hq : (100:ℝ) ≤ q) (hl : 1000 ≤ log (q:ℝ)) :
    (log q - 2/Real.sqrt q)*(dev x/q) + (tinyCount x:ℝ)/(100*(q:ℝ)^2) ≤ info x := by
  have hq' : 0 < (q:ℝ) := by linarith only [size H]
  have h := sum_le_sum (s:=univ) fun i _ => row_bound H hq hl i
  rw [sum_add_distrib, ←mul_sum, Fintype.sum_ite_mem, ←sum_mul, sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at h
  have he : (tinyCount x:ℝ) = ∑ i ∈ (J x)ᶜ, (((J x).filter (tiny x i)).card:ℝ) := by
    rw [tinyCount,Nat.cast_sum]
  rw [←he,show ∑ i, rowS x i = dev x from rfl] at h
  calc
    _ = ((log q - 2/Real.sqrt q)*dev x + (tinyCount x:ℝ)*(1/(100*(q:ℝ)))) / q := by
        field_simp
    _ ≤ _ := (div_le_iff₀ hq').mpr (h.trans_eq (by unfold info; ring))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_info
#print axioms PaperB.Overlap107.row_unmatched
#print axioms PaperB.Overlap107.row_overlap
