module
public import Precision141
public import Ends140

@[expose] public section

/-! The linearized rate clears the two finite tests at offsets
2u ± 3999u², with u = log ℓ / ℓ. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

private theorem margin141 {ℓ : ℝ} (hl : 10^36 ≤ ℓ) :
    exp (-ℓ^2/10) ≤ 2/ℓ ∧ 2/ℓ ≤ 2*((log ℓ)^2/ℓ) := by
  have hp : 0 < ℓ := by linarith only [hl]
  have hlog : 1 ≤ log ℓ :=
    (le_log_iff_exp_le hp).mpr (by linarith only [hl,exp_one_lt_d9])
  constructor
  · rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _),←mul_div_assoc]
    rw [le_div_iff₀ hp]
    linarith only [add_one_le_exp (ℓ^2/10),mul_le_mul_of_nonneg_left hl hp.le,hp]
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith only [hlog]) hp.le

variable {d q : ℕ} {x : ℝ}
theorem plus141 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hr : (d:ℝ)/q = log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 + x)
    (hb : |x| ≤ 1/10)
    (he : |Draw84.rate d q - (log (d:ℝ)*x/2 - log (log (d:ℝ)))| ≤
      1100*((log (log (d:ℝ)))^2/log d))
    (hx : 2*(log (log (d:ℝ))/log d) + 3999*(log (log (d:ℝ))/log d)^2 ≤ x) :
    positive137 d q := by
  refine ⟨hq,by rwa [hr,add_sub_cancel_left],?_⟩
  let ℓ := log (d:ℝ)
  have hp : 0 < ℓ := by linarith only [hl]
  have hz : 2*log ℓ + 3999*((log ℓ)^2/ℓ) ≤ ℓ*x := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx hp.le)
    change _ = ℓ*(2*(log ℓ/ℓ)+3999*(log ℓ/ℓ)^2)
    field_simp
  obtain ⟨h₁,h₂⟩ := margin141 hl
  linarith only [hz,(abs_le.mp he).1,h₁,h₂,show 0 ≤ 2/ℓ by positivity]

theorem minus141 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hr : (d:ℝ)/q = log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 + x)
    (hb : |x| ≤ 1/10)
    (he : |Draw84.rate d q - (log (d:ℝ)*x/2 - log (log (d:ℝ)))| ≤
      1100*((log (log (d:ℝ)))^2/log d))
    (hx : x ≤ 2*(log (log (d:ℝ))/log d) - 3999*(log (log (d:ℝ))/log d)^2) :
    negative140 d q := by
  have h : band140 d q := ⟨hq,by rwa [hr,add_sub_cancel_left]⟩
  refine ⟨h,?_⟩
  let ℓ := log (d:ℝ)
  have hp : 0 < ℓ := by linarith only [hl]
  have hz : ℓ*x ≤ 2*log ℓ - 3999*((log ℓ)^2/ℓ) := by
    refine (mul_le_mul_of_nonneg_left hx hp.le).trans_eq ?_
    change ℓ*(2*(log ℓ/ℓ)-3999*(log ℓ/ℓ)^2) = _
    field_simp
  have H := scale_of_band (band135 hq hl h.2).1 hl rfl rfl h.2
  have hq' : 1/(q:ℝ) ≤ 2/ℓ := by
    rw [div_le_div_iff₀ H.qp hp]
    linarith only [H.loglo,log_le_sub_one_of_pos H.qp]
  rw [neg_div]
  linarith only [hz,(abs_le.mp he).2,(margin141 hl).2,hq',show 0 ≤ 2/ℓ by positivity]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.plus141
#print axioms PaperB.Overlap107.minus141
