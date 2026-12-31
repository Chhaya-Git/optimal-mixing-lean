module
public import JSUpperRange

@[expose] public section

/-! Uniform numerical inequalities in the narrow colourability window. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 900000
variable {d q : ℕ}

theorem near_gap157 (h : nearColourability d q) :
    2*log (q:ℝ) < (d:ℝ)/q+1 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by have := h.1.1; omega)
  exact h.2.1.trans_le (add_le_add le_rfl
    (Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)))

theorem mass157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    (q:ℝ) * exp (-((d:ℝ)/q)) ≤ 3/(q:ℝ) := by
  have hq := (coreWide hl h.1).qp
  have hu : 1 ≤ log (3:ℝ) := (le_log_iff_exp_le (by norm_num)).mpr
    (by linarith only [exp_one_lt_d9])
  rw [←log_le_log_iff (mul_pos hq (exp_pos _)) (by positivity),
    log_mul hq.ne' (exp_pos _).ne',log_exp,log_div (by norm_num) hq.ne']
  linarith only [near_gap157 h,hu]

theorem coupon157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    -2*(q:ℝ)*log (Draw84.p d (q-1)) ≤ 7 := by
  have H := coreWide hl h.1
  have hp := H.qp
  have hq := H.params117.1
  have hd := H.params117.2.1
  have hcoupon := left_coupon140 (d:=d) (Q:=q-1) (r:=(d:ℝ)/q) (by omega) hd
    (by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,sub_add_cancel]; exact H.eqn)
    (by linarith only [hl,h.1.2.1])
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hcoupon
  have hh := (le_div_iff₀ hp).mp (mass157 hl h)
  linarith only [mul_le_mul_of_nonneg_left hcoupon hp.le,hh,mul_pos hp (exp_pos (-((d:ℝ)/q)))]

theorem positive157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hR : 32 < (q:ℝ)*allRate148 d q) : 0 < Draw84.rate d q := by
  have hp := (coreWide hl h.1).qp
  apply pos_of_mul_pos_right _ hp.le
  change (0:ℝ) < q*(allRate148 d q + log (Draw84.p d (q-1)))
  linarith only [coupon157 hl h,hR]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mass157
#print axioms PaperB.Overlap107.coupon157
#print axioms PaperB.Overlap107.positive157
