module
public import Defs144
public import Precision141
public import MeanO50

@[expose] public section

/-! The expected number of missed labels pays for the factor two in
the comparison with sampling without replacement. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000
variable {d k : ℕ} {ℓ : ℝ}

theorem missed146 (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hk : 2 ≤ k)
    (hw : (d:ℝ)/((k:ℝ)-1) ≤ ℓ-2*log ℓ+log 2+0.12) :
    0.44*ℓ ≤ (k:ℝ)*(1-1/(k:ℝ))^d := by
  have hp : 0 < ℓ := by linarith only [hl]
  have hk' : 0 < (k:ℝ)-1 := by
    linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hu : (d:ℝ)/((k:ℝ)-1) ≤ ℓ := by
    have hℓ := (le_log_iff_exp_le hp).mpr (by linarith only [hl,exp_one_lt_d9] : exp 1 ≤ ℓ)
    linarith only [hw,hℓ,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hq : exp ℓ/ℓ ≤ (k:ℝ) := by
    rw [←hd,div_le_iff₀ hp]
    linarith only [(div_le_iff₀ hk').mp hu,hp]
  have he : exp (-(ℓ-2*log ℓ+log 2+0.12)) ≤ exp (-(d:ℝ)/((k:ℝ)-1)) := by
    rw [neg_div]
    exact exp_le_exp.mpr (neg_le_neg hw)
  refine le_trans ?_ (MeanO50.exponential (show 1 < k by omega) d)
  apply le_trans _ (mul_le_mul hq he (exp_pos _).le (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,←exp_add,show ℓ + -(ℓ-2*log ℓ+log 2+0.12) =
    (2*log ℓ - log 2) + (-0.12) by ring,exp_add,exp_sub,exp_log (by norm_num : (0:ℝ) < 2),
    two_mul,exp_add,exp_log hp]
  rw [le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-0.12)) (sq_nonneg ℓ)]

theorem cost146 (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hk : 2 ≤ k)
    (hw : (d:ℝ)/((k:ℝ)-1) ≤ ℓ-2*log ℓ+log 2+0.12) :
    2*exp (-(k:ℝ)*(1-1/(k:ℝ))^d) ≤ exp (-0.4*ℓ) := by
  conv_lhs => lhs; rw [←exp_log (by norm_num : (0:ℝ) < 2)]
  rw [←exp_add,exp_le_exp]
  linarith only [missed146 hd hl hk hw,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.missed146
#print axioms PaperB.Overlap107.cost146
