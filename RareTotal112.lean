module
public import Rare112

@[expose] public section

/-! Absorb both witness sums and the extra-draw charge at once. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d D : ℕ} {ℓ r p x : ℝ}

theorem Scale.rare_window112 (H : Scale D q ℓ r) (hlo : D-2 ≤ d) (hhi : d ≤ D)
    (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q)
    (hx : 0 ≤ x) (hc : ((q:ℝ)-1)*x ≤ 1/20) :
    (1+tol q/2)*exp (-(d:ℝ)*(p-x)) ≤ (q:ℝ)^(-(4/5):ℝ) :=
  H.rare112 hhi (by omega) hp hg hx hc

theorem Scale.rare_total112 (H : Scale D q ℓ r) (hd : d ≤ D) :
    384*ℓ/q + 2*((d:ℝ)*3/q+1) * (q:ℝ)^(-(4/5):ℝ) ≤ (q:ℝ)^(-(2/3):ℝ) := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h₁ : (d:ℝ)*3/q ≤ 3*ℓ := by
    rw [div_le_iff₀ hq]
    linarith only [show (d:ℝ) ≤ D by exact_mod_cast hd,H.eqn,
      mul_le_mul_of_nonneg_right H.high hq.le]
  have h₂ : (q:ℝ)⁻¹ ≤ (q:ℝ)^(-(4/5):ℝ) := by
    rw [←Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith only [H.many]) (by norm_num)
  have h₃ : 400*ℓ * (q:ℝ)^(-(4/5):ℝ) ≤ (q:ℝ)^(-(2/3):ℝ) := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hl.ne',log_rpow hq,log_rpow hq]
    linarith only [H.loglo,H.big,H.loggap111,log_le_sub_one_of_pos (show (0:ℝ)<400 by norm_num)]
  rw [div_eq_mul_inv (384*ℓ)]
  refine le_trans ?_ h₃
  have h₄ : 384*ℓ+2*((d:ℝ)*3/q+1) ≤ 400*ℓ := by linarith only [h₁,H.lp]
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 384*ℓ),
    mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (q:ℝ)^(-(4/5):ℝ))]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.rare_window112
#print axioms PaperB.Overlap107.Scale.rare_total112
