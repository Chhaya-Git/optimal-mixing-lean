module
public import Power108

@[expose] public section

/-! Both additive errors fit strictly below the rate margin. -/
noncomputable section
namespace PaperB.Overlap107
open Real

theorem Scale.negligible {q d : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r)
    (he : ℓ = log (d:ℝ)) :
    exp (-(12/100)*ℓ^2) + (q:ℝ)*exp (-((d:ℝ)^(1/4:ℝ))) < exp (-(ℓ^2)/10) := by
  have hd : 0 < (d:ℝ) := by linarith only [H.dp,H.qp]
  have hl : 0 < ℓ := by linarith only [H.big]
  have hs : ℓ ≤ ℓ^2 := le_self_pow₀ H.lp (by decide)
  have hroot : ℓ^2 ≤ (d:ℝ)^(1/4:ℝ) := by
    rw [rpow_def_of_pos hd,←he,mul_one_div]
    refine le_trans ?_ (pow_div_factorial_le_exp (ℓ/4) (by positivity) 3)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right H.big (sq_nonneg ℓ),sq_nonneg ℓ]
  have hsecond : (q:ℝ)*exp (-((d:ℝ)^(1/4:ℝ))) ≤ exp (-(12/100)*ℓ^2) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      ((log_le_iff_le_exp H.qp).mp H.loghi) (exp_pos _).le) ?_
    rw [←exp_add,exp_le_exp]
    linarith only [hroot,H.big,mul_le_mul_of_nonneg_right H.big hl.le]
  have htwo : 2 < exp (ℓ^2/50) :=
    lt_of_lt_of_le (by linarith only [hs,H.big]) (add_one_le_exp _)
  refine lt_of_le_of_lt (add_le_add le_rfl hsecond) ?_
  rw [←two_mul,show -(ℓ^2)/10 = ℓ^2/50 + -(12/100)*ℓ^2 by ring,exp_add]
  exact mul_lt_mul_of_pos_right htwo (exp_pos _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.negligible
