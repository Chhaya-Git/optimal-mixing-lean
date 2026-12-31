module
public import JSUpperRange

@[expose] public section

/-!
Unmatched rows keep a full extra unit in the entropy coefficient.
The cutoff and Hellinger arguments adapt Unmatched107 and RowEntropy107.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Sharp
open Real Finset
set_option maxHeartbeats 1500000

private theorem small_cell {z a L : ℝ} (hz : 0 ≤ z) (ha : 0 < a)
    (hl : 0 < L) (hs : 4*L*z ≤ 1) (ht : 8*L*a ≤ 1) :
    L*(z-a)^2 + (if z ≤ a/2 then a/100 else 0) ≤ (√z-√a)^2 := by
  have h₁ : (√z+√a)^2 ≤ 2*(z+a) := by
    linarith only [sq_sqrt hz,sq_sqrt ha.le,sq_nonneg (√z-√a)]
  have h₂ : (z-a)^2 = (√z+√a)^2 * (√z-√a)^2 := by
    rw [← mul_pow, ← sq_sub_sq,sq_sqrt hz,sq_sqrt ha.le]
  have h₃ : L*(√z+√a)^2 ≤ 3/4 := by
    linarith only [hs,ht,mul_le_mul_of_nonneg_left h₁ hl.le]
  have h₄ : L*(z-a)^2 ≤ 3/4 * (√z-√a)^2 := by
    rw [h₂,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  split
  · rename_i h
    have h₅ : a^2/4 ≤ (z-a)^2 := by
      linarith only [sq_nonneg (z-a/2), mul_le_mul_of_nonneg_left h ha.le]
    have h₆ : a/12 ≤ (√z-√a)^2 := by
      apply le_of_mul_le_mul_left _ ha
      rw [h₂] at h₅
      linarith only [h₅,mul_le_mul_of_nonneg_right
        (show (√z+√a)^2 ≤ 3*a by linarith only [h,h₁]) (sq_nonneg (√z-√a))]
    linarith only [h₄,h₆,ha]
  · linarith only [h₄,sq_nonneg (√z-√a)]

private theorem log_margin {L : ℝ} (hl : 10000 ≤ L) :
    log (4*L)+2 ≤ L/100 := by
  have hp : 0 < L := by linarith
  have hc : log 4000 ≤ 9 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have he : (13:ℝ)/5 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    refine le_trans (b:=((13:ℝ)/5)^9) (by norm_num) ?_
    refine (pow_le_pow_left₀ (by norm_num) he 9).trans_eq ?_
    rw [← exp_nat_mul]
    norm_num
  have ht := log_le_sub_one_of_pos (show 0 < 4*L/4000 by positivity)
  rw [log_div (by positivity) (by norm_num)] at ht
  linarith only [hl,ht,hc]

private theorem large_cell {z a L : ℝ} (ha : 0 < a) (hl : 10000 ≤ L)
    (hu : z ≤ 99/100) (hs : 1 < 4*L*z) (ht : 8*L*a ≤ 1) :
    L*(z-a)^2 + (if z ≤ a/2 then a/100 else 0) ≤ z*log z + z*(L-1) - z + a := by
  have hp : 0 < L := by linarith
  have hza : a < z := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hs,ht]
  have hz := ha.trans hza
  have h₁ : 1/(4*L) ≤ z := (div_le_iff₀ (by positivity)).mpr (by linarith only [hs])
  have h₂ := log_le_log (by positivity) h₁
  rw [one_div,log_inv] at h₂
  have h₃ : 2-L/100 ≤ log z := by linarith only [h₂,log_margin hl]
  have h₄ : (z-a)^2 ≤ (99/100)*z :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hza.le) (sub_le_self z ha.le) 2).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hu hz.le)
  rw [ite_eq_right (by linarith only [ha,hza] : ¬z ≤ a/2)]
  linarith only [mul_le_mul_of_nonneg_left h₄ hp.le,mul_le_mul_of_nonneg_left h₃ hz.le,ha]

theorem unmatched_cell {q : ℕ} (hq : (100:ℝ) ≤ q) (hl : 10000 ≤ log (q:ℝ))
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 99/100) :
    (log (q:ℝ)+1)*(z-1/q)^2 + (if z ≤ 1/(2*q) then 1/(100*(q:ℝ)) else 0) ≤
    z*log z + z*log q - z + 1/q := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have ha : 0 < 1/(q:ℝ) := by positivity
  have hL : 0 < log (q:ℝ) := by linarith only [hl]
  have ht : 8*(log (q:ℝ)+1)*(1/q) ≤ 1 := by
    have hm := pow_div_factorial_le_exp (log q) hL.le 2
    rw [exp_log hp] at hm
    norm_num [Nat.factorial] at hm
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hm, mul_le_mul_of_nonneg_right hl hL.le,hl]
  rw [show 1/(2*(q:ℝ)) = (1/q)/2 by ring, show 1/(100*(q:ℝ)) = (1/q)/100 by ring]
  rcases le_or_gt (4*(log (q:ℝ)+1)*z) 1 with hs|hs
  · have h := Flags.Secant.sqrt_cost hz ha.le (fun _ => ha)
    unfold Flags.plog at h
    rw [one_div,log_inv] at h
    refine (small_cell hz ha (by linarith only [hl] : 0 < log (q:ℝ)+1) hs ht).trans ?_
    rw [one_div]
    linarith only [h]
  simpa only [add_sub_cancel_right] using large_cell ha (by linarith only [hl] : 10000 ≤ log (q:ℝ)+1) hu hs ht

variable {q : ℕ} {x : Fin q → Fin q → ℝ}

theorem row_sum (H : Balanced x) (i : Fin q) : ∑ j, R x i j = 1 := by
  unfold R
  rw [← mul_sum,H.row,mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]

theorem row_unmatched (H : Balanced x) (hq : (100:ℝ) ≤ q) (hl : 10000 ≤ log (q:ℝ))
    (i : Fin q) (hi : i ∉ J x) (T : Finset (Fin q)) :
    (log q+1) * rowS x i + ((T.filter (tiny x i)).card : ℝ) * (1/(100*(q:ℝ))) ≤
      log q + ∑ j, R x i j * log (R x i j) := by
  have hq' : (q:ℝ) ≠ 0 := by linarith only [size H]
  have hu (j : Fin q) : R x i j ≤ 99 / 100 :=
    (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,⟨j,h⟩⟩))).le
  have hn (j : Fin q) : 0 ≤ R x i j := mul_nonneg (Nat.cast_nonneg _) (H.nn i j)
  have hc (j : Fin q) :
      (log q+1)*(R x i j - 1/q)^2 + (if tiny x i j then 1/(100*(q:ℝ)) else 0) ≤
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

end PaperB.Overlap107.Sharp
#print axioms PaperB.Overlap107.Sharp.row_unmatched
