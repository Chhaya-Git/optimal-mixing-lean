module
public import PairRate107
public import RowEntropy107

@[expose] public section

/-! For an arbitrary balanced overlap, the summed row deficits give the
displacement from the permutation endpoint. The tangent of the logarithm
there has negative correction, so its denominator may be increased. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1200000

variable {q : ℕ} {x : Fin q → Fin q → ℝ}

theorem row_deficit_nn (H : Balanced x) (i : Fin q) :
    0 ≤ 1 - ∑ j, (R x i j)^2 := by
  have hn (j : Fin q) : 0 ≤ R x i j := mul_nonneg (Nat.cast_nonneg _) (H.nn i j)
  have hs : ∑ j, R x i j = 1 := by
    unfold R
    rw [←mul_sum,H.row,mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]
  refine sub_nonneg.mpr ((sum_le_sum (s:=univ) (f:=fun j => (R x i j)^2)
    (g:=R x i) fun j _ => ?_).trans_eq hs)
  rw [sq]
  exact mul_le_of_le_one_right (hn j)
    ((single_le_sum (f:=R x i) (fun k _ => hn k) (mem_univ j)).trans_eq hs)

theorem sum_deficit (H : Balanced x) :
    (∑ i, (1 - ∑ j, (R x i j)^2)) = (q:ℝ)-1-dev x := by
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,R,mul_pow,←mul_sum,deviation H]
  ring

theorem info_rows (H : Balanced x) :
    1/(q:ℝ) * (∑ i, entropy (R x i)) = log q - info x := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have h := sum_congr (s₁:=univ) rfl fun i _ => row_info H i
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,←mul_sum] at h
  simp only [entropy,sum_neg_distrib,info]
  rw [one_div,inv_mul_eq_div,div_eq_iff hp.ne']
  linarith only [h]

theorem endpoint_log {Q S : ℝ} (hq : 2 < Q) (hn : 0 ≤ S) (hs : S ≤ Q-1) :
    log (1+S/(Q-1)^2) ≤ -log (1-1/Q) - (Q-1-S)/Q^2 := by
  have h : 0 < Q := by linarith
  have h' : 0 < Q-1 := by linarith
  have hu : 0 < 1-1/Q := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  have hv : 0 < 1+S/(Q-1)^2 := by positivity
  have he : (1+S/(Q-1)^2)*(1-1/Q)-1 = -(Q-1-S)/(Q*(Q-1)) := by
    field_simp
    ring
  have hd := log_le_sub_one_of_pos (mul_pos hv hu)
  rw [log_mul hv.ne' hu.ne',he,neg_div] at hd
  have hc := div_le_div_of_nonneg_left (sub_nonneg.mpr hs) (mul_pos h h')
    (show Q*(Q-1) ≤ Q^2 by linarith)
  linarith only [hc,hd]

theorem overlap_log (H : Balanced x) :
    log (1+dev x/((q:ℝ)-1)^2) ≤
      -log (1-1/(q:ℝ)) - (∑ i, (1 - ∑ j, (R x i j)^2))/(q:ℝ)^2 := by
  have hs := sum_nonneg (s:=univ) fun i _ => row_deficit_nn H i
  rw [sum_deficit H] at hs ⊢
  exact endpoint_log (size H) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sub_nonneg.mp hs)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_deficit_nn
#print axioms PaperB.Overlap107.sum_deficit
#print axioms PaperB.Overlap107.info_rows
#print axioms PaperB.Overlap107.endpoint_log
#print axioms PaperB.Overlap107.overlap_log
