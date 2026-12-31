module
public import SpacingSpacing140

@[expose] public section

/- Joint source Edges84.lean from lean84, renaming local imports for the combined replay. -/
/-! Elementary comparisons at the edges of the transition band. -/
namespace PaperB.Draw84
open Real

/-- On the band, the number of draws per name is at least half of log d. -/
theorem band_lower {d q : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (hl : 100 ≤ Real.log (d:ℝ))
    (hb : |(d:ℝ) / q - (Real.log (d:ℝ) - 2*Real.log (Real.log (d:ℝ)) + Real.log 2)| ≤ 1/10) :
    Real.log (d:ℝ)/2 ≤ (d:ℝ)/q := by
  by_contra! hlt
  have hpos : 0 < (d:ℝ) / q := div_pos (by exact_mod_cast hd)
    (by exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide) hq))
  have hL : 0 < Real.log (d:ℝ) := by linarith only [hpos, hlt]
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.log (d:ℝ) / 8 by positivity)
  rw [Real.log_div hL.ne' (by norm_num)] at h
  linarith [(abs_le.mp hb).1, Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num),
    Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

/-- The exponential error is at most the reciprocal of the palette size. -/
theorem band_small {d q : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (hl : 100 ≤ Real.log (d:ℝ))
    (hb : |(d:ℝ) / q - (Real.log (d:ℝ) - 2*Real.log (Real.log (d:ℝ)) + Real.log 2)| ≤ 1/10) :
    Real.exp (-(Real.log (d:ℝ))^2/10) ≤ 1/(q:ℝ) := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hqd : (q:ℝ) ≤ d :=
    (one_le_div hq₀).mp (by linarith [band_lower hd hq hl hb])
  calc Real.exp (-(Real.log (d:ℝ))^2/10)
      ≤ Real.exp (-(Real.log (d:ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
    _ = 1/(d:ℝ) := by rw [Real.exp_neg, Real.exp_log hd₀, one_div]
    _ ≤ 1/(q:ℝ) := one_div_le_one_div_of_le hq₀ hqd

end PaperB.Draw84

#print axioms PaperB.Draw84.band_lower
#print axioms PaperB.Draw84.band_small
