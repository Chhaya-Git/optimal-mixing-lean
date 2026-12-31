module
public import Setup91

@[expose] public section

namespace PaperB.Penalty87
open Real

/-- Passing from the full palette to the alternative colours preserves
the required degree and palette bounds throughout the band. -/
theorem band_ratios {d Q ℓ : ℝ} (hq : 0 ≤ Q) (hl : 220 ≤ ℓ)
    (hl' : 20 ≤ log ℓ) (hd : 10000*ℓ^3 ≤ d)
    (hband : |d/(Q+1) - (ℓ - 2*log ℓ + log 2)| ≤ 1/10) :
    32 ≤ Q ∧ Q+1 ≤ d ∧ 10*d ≤ Q^2-1 ∧ 1000*ℓ^2 ≤ Q ∧
      ℓ/2 ≤ d/Q ∧ d/Q ≤ ℓ := by
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hq₁ : 0 < Q+1 := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp hband
  have hlow : ℓ/2 ≤ d/(Q+1) := by
    have h := log_le_sub_one_of_pos (show 0 < ℓ/8 by positivity)
    rw [log_div hl₀.ne' (by norm_num)] at h
    linarith only [hl, hlo, h, log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num),
      log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have hupper : d ≤ (ℓ-1)*(Q+1) := by
    apply (div_le_iff₀ hq₁).mp
    linarith only [hl', hhi, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hfull : 10000*ℓ^2 ≤ Q+1 := by
    apply le_of_mul_le_mul_left _ hl₀
    linarith only [hd, hupper, hq]
  have hsq : ℓ ≤ ℓ^2 := by
    nlinarith only [hl, sq_nonneg (ℓ-1)]
  have hbig : 1000*ℓ^2 ≤ Q := by linarith only [hfull, hsq, hl]
  have hge : 32 ≤ Q := by linarith only [hbig, hsq, hl]
  have hq₀ : 0 < Q := by linarith only [hge]
  have hsmall : d ≤ ℓ*Q := by linarith only [hupper, hbig, hsq, hl]
  refine ⟨hge, ?_, ?_, hbig, ?_, (div_le_iff₀ hq₀).mpr hsmall⟩
  · exact (one_le_div hq₁).mp (by linarith only [hl, hlow])
  · have hgap : 10*ℓ+1 ≤ Q := by linarith only [hbig, hsq, hl]
    linarith only [mul_le_mul_of_nonneg_right hgap hq, hsmall, hge]
  · apply (le_div_iff₀ hq₀).mpr
    linarith only [(le_div_iff₀ hq₁).mp hlow, hl₀]

end PaperB.Penalty87

#print axioms PaperB.Penalty87.band_ratios
