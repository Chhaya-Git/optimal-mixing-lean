module
public import SmallTest111
public import InitialScale111

@[expose] public section

/-! Explicit numerical choices for the two marked letters. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

theorem Scale.loggap111 (H : Scale d q ℓ r) : log ℓ ≤ ℓ/1000 := by
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hz := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
  rw [log_div hℓ.ne' (by norm_num)] at hz
  linarith only [hz,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]

theorem Scale.quadratic111 (H : Scale (d+2) q ℓ r) :
    ((d:ℝ)+2) * ((d:ℝ)+1) * 2 * 2 * tailCost111 q (ℓ/100) (ℓ/30) ≤ √q := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hd : (d:ℝ)+2 ≤ ℓ*q := by
    have he := H.eqn
    push_cast at he
    exact he.trans_le (mul_le_mul_of_nonneg_right H.high hq.le)
  have hA : ((d:ℝ)+2) * ((d:ℝ)+1) ≤ (ℓ*q)*(ℓ*q) :=
    mul_le_mul hd (by linarith only [hd]) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 2))
    (tailCost_nn111 q (ℓ/100) (ℓ/30))).trans ?_
  unfold tailCost111
  rw [show ℓ*q*(ℓ*q)*2*2*(exp (4*(ℓ/30)+4*(ℓ/100))*((q:ℝ)⁻¹)^2) =
      4*ℓ^2 * exp (4*(ℓ/30)+4*(ℓ/100)) by field_simp; ring]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_sqrt hq.le]
  push_cast
  linarith only [H.loglo,H.loggap111,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem Scale.row_lower111 (H : Scale (d+2) q ℓ r) {p : ℝ}
    (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    log (q:ℝ) - ℓ/100 ≤ (d:ℝ)*p := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have ht : tol q ≤ 1/1000 := by
    rw [←log_le_log_iff H.tol_bounds.1 (by norm_num),tol,log_rpow hq,log_div (by norm_num) (by norm_num),log_one]
    linarith only [H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)]
  have hr := log_le_log (mul_pos hq (exp_pos _)) H.upper
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at hr
  have he := H.eqn
  push_cast at he
  have hv : r*((q:ℝ)-1) ≤ d := by linarith only [he,H.low]
  have hx : (999:ℝ)/1000 ≤ ((q:ℝ)-1)*p := by linarith only [(abs_le.mp hg).1,ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hp)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by linarith only [H.low]))
  linarith only [hr,H.loggap111,H.big,H.high,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.quadratic111
#print axioms PaperB.Overlap107.Scale.row_lower111
