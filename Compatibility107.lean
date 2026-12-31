module
public import Overlap107

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1000000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}


variable (H : Balanced x)
include H

theorem average : ∑ i, ∑ j, x i j * avail x i j =
    (1-1/(q:ℝ))^2 * (1 + dev x / ((q:ℝ)-1)^2) := by
  have hq : (q:ℝ) ≠ 0 := by linarith only [size H]
  have hQ : (q:ℝ)-1 ≠ 0 := by linarith only [size H]
  have he (i j : Fin q) : x i j * avail x i j =
      (1-2/(q:ℝ))*x i j + x i j ^ 2 := by rw [allowed H];ring
  simp only [he,sum_add_distrib,←mul_sum,total H,deviation H]
  field_simp
  ring

theorem compatibility :
    (∑ i, ∑ j, x i j * log (avail x i j)) - 2*log (1-1/(q:ℝ)) ≤
      log (1 + dev x / ((q:ℝ)-1)^2) := by
  let t := 1 + dev x / ((q:ℝ)-1)^2
  let m := (1-1/(q:ℝ))^2 * t
  have hq := size H
  have hu : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hd : 0 ≤ dev x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have hm : 0 < m := by unfold m; positivity
  have hm' : ∑ i, ∑ j, x i j * avail x i j = m := average H
  have hl : log m = 2*log (1-1/(q:ℝ)) + log t := by
    unfold m
    rw [log_mul (by positivity) ht.ne',log_pow]
    norm_num
  have hb (i j : Fin q) : x i j * log (avail x i j) - log m*x i j ≤
      x i j * avail x i j/m - x i j := by
    have hp := positive H i j
    have h := log_le_sub_one_of_pos (div_pos hp hm)
    rw [log_div hp.ne' hm.ne'] at h
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left h (H.nn i j)]
  have hs := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hb i j
  simp only [sum_sub_distrib,←mul_sum,←sum_div,hm',total H,div_self hm.ne'] at hs
  change _ ≤ log t
  linarith only [hl,hs]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.average
#print axioms PaperB.Overlap107.compatibility
