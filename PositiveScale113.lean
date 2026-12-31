module
public import Axis113

@[expose] public section

/-! The exponential correction at a light cell contributes a quadratic
error at most √q Δ². The smaller linear cost includes the product mass. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q D : ℕ} {ℓ r a c m : ℝ}

namespace Scale
variable (H : Scale D q ℓ r)
include H

private theorem positive_line113 (ha : 0 ≤ a) (hi : |((q:ℝ)-1)*a-1| ≤ tol q) :
    r-1 ≤ (D:ℝ)*a := by
  rw [H.eqn]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).1
    (show 0 ≤ r by linarith only [H.low]),mul_nonneg (show 0 ≤ r by linarith only [H.low]) ha,
    H.tiny112.1,mul_le_mul_of_nonneg_right H.high H.tol_bounds.1.le]

theorem positive_square113 (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hi : |((q:ℝ)-1)*a-1| ≤ tol q) (hj : |((q:ℝ)-1)*c-1| ≤ tol q)
    (hm : 0 ≤ m) (hs : ((q:ℝ)-1)*m ≤ 1/40) :
    (D:ℝ)^2 * (exp (-(D:ℝ)*a) * exp (-(D:ℝ)*c)) * exp ((D:ℝ)*m) ≤ √q := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hd : 0 < (D:ℝ) := by linarith only [H.dp,H.qp]
  have hdq : (D:ℝ) ≤ ℓ*q := H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le)
  have hsm : (D:ℝ)*m ≤ ℓ/30 := by
    have hv : (D:ℝ) ≤ (4*ℓ/3)*((q:ℝ)-1) := by
      linarith only [hdq,mul_le_mul_of_nonneg_left H.many hℓ.le,hℓ]
    linarith only [mul_le_mul_of_nonneg_right hv hm,mul_le_mul_of_nonneg_left hs hℓ.le]
  have hr := log_le_log (mul_pos hq (exp_pos _)) H.upper
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at hr
  have hd' := log_le_log hd hdq
  rw [log_mul hℓ.ne' hq.ne'] at hd'
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_exp,log_exp,log_sqrt hq.le]
  push_cast
  linarith only [H.positive_line113 ha hi,H.positive_line113 hc hj,hsm,hr,hd',
    H.loggap111,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem positive_charge113 (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hi : |((q:ℝ)-1)*a-1| ≤ tol q) (hj : |((q:ℝ)-1)*c-1| ≤ tol q) :
    4*fine112 q ℓ + (D:ℝ)*(a*c) ≤ tol q / √q := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hdq : (D:ℝ) ≤ ℓ*q := H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le)
  have hp : (D:ℝ)*(a*c) ≤ ℓ*q*((3/(q:ℝ))*(3/q)) :=
    mul_le_mul hdq (mul_le_mul (H.good_mass112 hi) (H.good_mass112 hj) hc (by positivity))
      (mul_nonneg ha hc) (by positivity)
  refine le_trans (b := 10^6 * ℓ^2/(q:ℝ)) ?_ ?_
  · refine (add_le_add le_rfl hp).trans ?_
    unfold fine112
    field_simp
    nlinarith only [H.lp]
  have ht := H.tol_bounds.1
  rw [←log_le_log_iff (by positivity) (by positivity),log_div (by positivity) hq.ne',
    log_div ht.ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,
    log_sqrt hq.le,tol,log_rpow hq]
  push_cast
  linarith only [H.loggap111,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.positive_square113
#print axioms PaperB.Overlap107.Scale.positive_charge113
