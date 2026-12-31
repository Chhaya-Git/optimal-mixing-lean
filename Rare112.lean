module
public import ScalarBase112
public import TailScale111

@[expose] public section

/-! At a good label, avoiding the line except for a small intersection
costs at most q^(-4/5). Even after summing the witnesses on both axes
the resulting error is at most q^(-2/3). -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d D : ℕ} {ℓ r p x : ℝ}

theorem Scale.rare112 (H : Scale D q ℓ r) (hd : d ≤ D) (hd' : D ≤ d+2)
    (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q)
    (hx : 0 ≤ x) (hc : ((q:ℝ)-1)*x ≤ 1/20) :
    (1+tol q/2)*exp (-(d:ℝ)*(p-x)) ≤ (q:ℝ)^(-(4/5):ℝ) := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have ht := H.tol_bounds.1
  have ht' : tol q ≤ 1/1000 := by
    linarith only [H.tiny112.1,mul_le_mul_of_nonneg_right H.lp ht.le]
  have hr := log_le_log (mul_pos hq (exp_pos _)) H.upper
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at hr
  have hD : (D:ℝ) ≤ d+2 := by exact_mod_cast hd'
  have hm : r*((q:ℝ)-1) ≤ d := by linarith only [hD,H.eqn,H.low]
  have h₁ : 999/1000*r ≤ d*p := by
    linarith only [mul_le_mul_of_nonneg_right hm hp,
      mul_le_mul_of_nonneg_left (show 999/1000 ≤ ((q:ℝ)-1)*p by
        linarith only [ht',(abs_le.mp hg).1]) (by linarith only [H.low] : 0 ≤ r)]
  have h₂ : (d:ℝ)*x ≤ ℓ/15 := by
    have hv : (d:ℝ) ≤ (4*ℓ/3)*((q:ℝ)-1) := by
      linarith only [show (d:ℝ) ≤ D by exact_mod_cast hd,H.eqn,mul_le_mul_of_nonneg_right H.high hq.le,
        mul_le_mul_of_nonneg_left H.many hℓ.le,hℓ]
    linarith only [mul_le_mul_of_nonneg_right hv hx,mul_le_mul_of_nonneg_left hc hℓ.le]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_rpow hq]
  linarith only [h₁,h₂,H.loglo,H.loggap111,H.big,hr,
    log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num),
    log_le_sub_one_of_pos (show 0 < 1+tol q/2 by positivity),ht']

theorem Scale.rare_sum112 (H : Scale D q ℓ r) (hd : d ≤ D) :
    2*((d:ℝ)*3/q+1) * (q:ℝ)^(-(4/5):ℝ) ≤ (q:ℝ)^(-(2/3):ℝ) := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h₁ : (d:ℝ)*3/q ≤ 3*ℓ := by
    rw [div_le_iff₀ hq]
    linarith only [show (d:ℝ) ≤ D by exact_mod_cast hd,H.eqn,
      mul_le_mul_of_nonneg_right H.high hq.le]
  refine (mul_le_mul_of_nonneg_right (show 2*((d:ℝ)*3/q+1) ≤ 8*ℓ by
    linarith only [h₁,H.lp]) (by positivity : 0 ≤ (q:ℝ)^(-(4/5):ℝ))).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hl.ne',log_rpow hq,log_rpow hq]
  linarith only [H.loglo,H.big,H.loggap111,log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.rare112
#print axioms PaperB.Overlap107.Scale.rare_sum112
