module
public import Scale106
public import Rate106

@[expose] public section

/-! The same entropy coefficient applies as soon as the auxiliary rate
parameter reaches the base value. -/
noncomputable section
namespace PaperB.Redraw93
open Real Steps103
set_option maxHeartbeats 1500000
variable {n d q : ℕ} {u : ℝ}

theorem rate_coef106 (hq : RangeF50.Range n d q (log d)) (hu : 10000*log (d:ℝ) ≤ u) :
    let ℓ := log (d:ℝ)
    let J := steps n d ℓ
    let B := (n:ℝ)*log q
    (B/J+2)*(1+((20*√(d:ℝ)/u+1/10^10)/Allowance50.cutoff n d ℓ)*J)/(1/10^10)
      ≤ 10^12*(d:ℝ)^3*ℓ^11 := by
  have hd := hq.data.hd
  have hl := hq.data.hℓ
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.colors)
  refine le_trans ?_ (coef106 hq)
  unfold Explicit72.coef
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (by positivity)) (by norm_num)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) le_rfl)
    (by unfold Allowance50.cutoff; positivity)) (by positivity)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.rate_coef106
