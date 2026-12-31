module
public import Setup91

@[expose] public section

namespace PaperB.Penalty87
open Real

/-- The scale lower bound already covers the cost of deleted sites. -/
theorem gain_scale91 {d Q : ℕ} {ℓ B : ℝ} (hB : 0 ≤ B) (hl : 0 < ℓ)
    (hlog : 600*(1+2*B) ≤ log ℓ) (hD : ℓ^2/4 ≤ scaleD d Q) :
    100*ℓ ≤ scaleD d Q := by
  have hlarge : 400 ≤ ℓ := by linarith only [hB, hlog, log_le_sub_one_of_pos hl]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hlarge hl.le]) hD

/-- The same hypotheses give the stronger price needed for flexible sites
when the mean load d/Q is at most ℓ. -/
theorem gain_strength91 {d Q : ℕ} {ℓ B : ℝ} (hB : 0 ≤ B)
    (ha : (d:ℝ)/Q ≤ ℓ) (hl : 0 < ℓ)
    (hlog : 600*(1+2*B) ≤ log ℓ) (hD : ℓ^2/4 ≤ scaleD d Q) :
    15*(1+2*B)*ℓ ≤ strength d Q (log ℓ/2) := by
  have hpos : 0 < log ℓ/2 := by linarith only [hB, hlog]
  have hden : 0 < (d:ℝ)/Q + log ℓ/2 := by positivity
  have hup : (d:ℝ)/Q + log ℓ/2 ≤ 2*ℓ := by
    linarith only [ha, log_le_sub_one_of_pos hl, hl]
  have hlo : 240*(1+2*B) ≤ log ℓ/2 := by linarith only [hB, hlog]
  unfold strength
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← mul_div_assoc, le_div_iff₀ hden]
  have h₁ := mul_le_mul_of_nonneg_left hup (show 0 ≤ 15*(1+2*B)*ℓ*2 by positivity)
  have h₂ := mul_le_mul hD hlo (by positivity) (le_trans (by positivity) hD)
  linarith only [h₁, h₂]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.gain_scale91
#print axioms PaperB.Penalty87.gain_strength91
