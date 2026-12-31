module
public import Decay115
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The shrinking log-over-root window. At its boundary the quadratic
rate costs c log² n, which absorbs both histogram factors. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000

def window117 (n : ℕ) := Real.log n / Real.sqrt n

theorem window_tendsto117 : Tendsto window117 atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  unfold window117
  simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
    h.comp tendsto_natCast_atTop_atTop

theorem window_nn117 (n : ℕ) : 0 ≤ window117 n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [window117,h]
  exact div_nonneg (log_nonneg (by exact_mod_cast h)) (sqrt_nonneg _)

theorem window_square117 (n : ℕ) : (n:ℝ)*(window117 n)^2 = (log (n:ℝ))^2 := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [window117,h]
  rw [window117,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ (by positivity)]

theorem window_decay117 (A B d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => loss115 A B d n * exp (-(n:ℝ)*(c*(window117 n)^2)))
      atTop (nhds 0) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => ?_) ?_
  · unfold loss115
    positivity
  filter_upwards [eventually_ge_atTop (d+2),
    hl.eventually (eventually_ge_atTop ((2*((A:ℝ)+B)+1)/c))] with n hn hg
  have hnd : (d:ℝ)+2 ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith only [hnd,Nat.cast_nonneg (α:=ℝ) d]
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have h₁ : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
    nlinarith only [hnd,hn1,Nat.cast_nonneg (α:=ℝ) d]
  have h₂ : (n:ℝ)*d+1 ≤ (n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hnd hp.le,hn1]
  have hw : loss115 A B d n ≤ ((n:ℝ)^2)^(A+B) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ A)
      (pow_le_pow_left₀ (by positivity) h₂ B) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_pow,log_exp,log_inv,
    neg_mul,mul_left_comm (n:ℝ) c,window_square117]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hg) (log_nonneg hn1)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.window_tendsto117
#print axioms PaperB.Overlap107.window_nn117
#print axioms PaperB.Overlap107.window_square117
#print axioms PaperB.Overlap107.window_decay117
