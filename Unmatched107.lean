module
public import Overlap107

@[expose] public section

/-! A cellwise entropy estimate for the unmatched rows. Near zero,
the Hellinger bound leaves at least a quarter of its cost in reserve.
Above the cutoff, a single logarithmic tangent is sufficient. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1200000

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

private theorem log_margin {L : ℝ} (hl : 1000 ≤ L) :
    log (4*L)+1 ≤ L/100 := by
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

private theorem large_cell {z a L : ℝ} (ha : 0 < a) (hl : 1000 ≤ L)
    (hu : z ≤ 99/100) (hs : 1 < 4*L*z) (ht : 8*L*a ≤ 1) :
    L*(z-a)^2 + (if z ≤ a/2 then a/100 else 0) ≤ z*log z + z*L - z + a := by
  have hp : 0 < L := by linarith
  have hza : a < z := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hs,ht]
  have hz := ha.trans hza
  have h₁ : 1/(4*L) ≤ z := (div_le_iff₀ (by positivity)).mpr (by linarith only [hs])
  have h₂ := log_le_log (by positivity) h₁
  rw [one_div,log_inv] at h₂
  have h₃ : 1-L/100 ≤ log z := by linarith only [h₂,log_margin hl]
  have h₄ : (z-a)^2 ≤ (99/100)*z :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hza.le) (sub_le_self z ha.le) 2).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hu hz.le)
  rw [ite_eq_right (by linarith only [ha,hza] : ¬z ≤ a/2)]
  linarith only [mul_le_mul_of_nonneg_left h₄ hp.le,mul_le_mul_of_nonneg_left h₃ hz.le,ha]

theorem unmatched_cell {q : ℕ} (hq : (100:ℝ) ≤ q) (hl : 1000 ≤ log (q:ℝ))
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 99/100) :
    log (q:ℝ)*(z-1/q)^2 + (if z ≤ 1/(2*q) then 1/(100*(q:ℝ)) else 0) ≤
    z*log z + z*log q - z + 1/q := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have ha : 0 < 1/(q:ℝ) := by positivity
  have hL : 0 < log (q:ℝ) := by linarith only [hl]
  have ht : 8*log (q:ℝ)*(1/q) ≤ 1 := by
    have hm := pow_div_factorial_le_exp (log q) hL.le 2
    rw [exp_log hp] at hm
    norm_num [Nat.factorial] at hm
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hm, mul_le_mul_of_nonneg_right hl hL.le,hL]
  rw [show 1/(2*(q:ℝ)) = (1/q)/2 by ring, show 1/(100*(q:ℝ)) = (1/q)/100 by ring]
  rcases le_or_gt (4*log (q:ℝ)*z) 1 with hs|hs
  · have h := Flags.Secant.sqrt_cost hz ha.le (fun _ => ha)
    unfold Flags.plog at h
    rw [one_div,log_inv] at h
    refine (small_cell hz ha hL hs ht).trans ?_
    rw [one_div]
    linarith only [h]
  exact large_cell ha hl hu hs ht

end PaperB.Overlap107
#print axioms PaperB.Overlap107.unmatched_cell
