module
public import Shift112
public import Derivative84

@[expose] public section

/-! At the transition, even redistributing the whole omitted mass
among the remaining names gives a small enough change in log coverage. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {k : ℕ}
open Draw84

theorem Scale.small_uniform112 (H : Scale d q ℓ r) (hk : 2 ≤ k) (hu : k ≤ q) :
    (d:ℝ)*(1-1/(k:ℝ))^(d-1)/k ≤ 12*ℓ^2/q := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hq := H.qp
  have hr : 1 ≤ r := by linarith only [H.low]
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hy : r ≤ (d:ℝ)/k := by
    rw [le_div_iff₀ hp,H.eqn]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by linarith)
  have hn : 1 ≤ d := by
    have hh : (1:ℝ) ≤ d := by linarith only [H.dp,H.many]
    exact_mod_cast hh
  have hv : 0 ≤ 1-1/(k:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have he : (1-1/(k:ℝ))^(d-1) ≤ exp (-(d:ℝ)/k) * exp 1 := by
    have h : 1-1/(k:ℝ) ≤ exp (-(1/(k:ℝ))) := by linarith only [add_one_le_exp (-(1/(k:ℝ)))]
    refine (pow_le_pow_left₀ hv h (d-1)).trans ?_
    rw [←exp_nat_mul,Nat.cast_sub hn,Nat.cast_one,←exp_add,exp_le_exp]
    field_simp
    linarith
  rw [mul_div_right_comm]
  rw [neg_div] at he
  have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (d:ℝ)/k by positivity)
  rw [← mul_assoc] at hx
  refine hx.trans ((mul_le_mul (decay112 hr hy)
    (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) (exp_pos _).le (by positivity)).trans ?_)
  rw [le_div_iff₀ hq]
  have hh := mul_le_mul H.high H.upper (by positivity) hl.le
  linarith only [hh]

theorem Scale.tiny_uniform112 (H : Scale d q ℓ r) :
    12*ℓ^2/q ≤ (tol q)^3/100 := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have ht := H.tol_bounds.1
  rw [div_le_div_iff₀ hq (by norm_num),←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) hq.ne',log_pow,log_pow,tol,log_rpow hq]
  push_cast
  linarith only [H.big,H.loglo,H.loggap111,log_le_sub_one_of_pos (show (0:ℝ)<12 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ)<100 by norm_num)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.small_uniform112
#print axioms PaperB.Overlap107.Scale.tiny_uniform112
