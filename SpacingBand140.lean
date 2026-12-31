module
public import SpacingSpacing140

@[expose] public section

/- Joint source Band84.lean from lean84, renaming local imports for the combined replay. -/
/-! The band ensures the hypotheses for the two finite spacing estimates. -/

noncomputable section
namespace PaperB.Draw84
open Real

/-- A lower bound on the expected number of missed names, in logarithms. -/
private lemma missed_lower {d : ℕ} {q : ℝ} (hq : 2 < q) :
    log (q - 1) - (d : ℝ) / (q - 2) ≤ log ((q - 1) * (1 - 1 / (q - 1)) ^ d) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hp : 0 < 1 - 1 / (q - 1) := sub_pos.mpr ((div_lt_one hq1).mpr (by linarith))
  have hb : -(1 / (q - 2)) ≤ log (1 - 1 / (q - 1)) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hp)
    have h : 1 - 1 / (q - 1) = (q - 2) / (q - 1) := by field_simp; ring
    rw [h, inv_div]
    apply le_of_eq
    field_simp
    ring
  rw [log_mul hq1.ne' (pow_pos hp d).ne', log_pow]
  linear_combination (d : ℝ) * hb

/-- In the band the expected number of missed names on q−1 names is at least
four. This supplies the spacing hypothesis without any further restriction on q. -/
theorem band_room {d q : ℕ} (hd : 0 < d) (hq : 2 ≤ q) (hl : 100 ≤ Real.log (d:ℝ))
    (hb : |(d:ℝ) / q - (Real.log (d:ℝ) - 2*Real.log (Real.log (d:ℝ))
      + Real.log 2)| ≤ 1/10) : Room d (q-1) := by
  let ℓ := log (d : ℝ)
  change 100 ≤ ℓ at hl
  have hl0 : 0 < ℓ := by linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq0 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := by linarith
  have h₁ : 1 / 2 ≤ log 2 := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
    norm_num
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₄ : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hlo : 6 * log 2 ≤ log ℓ := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2^6) (show (2 : ℝ)^6 ≤ ℓ by linarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hhi : 3 * log ℓ ≤ ℓ := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < ℓ / 4)
    rw [log_div hl0.ne' (by norm_num), h₄] at h
    linarith
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hb
  change -(1 / 10) ≤ (d : ℝ) / q - (ℓ - 2 * log ℓ + log 2) at hr₁
  change (d : ℝ) / q - (ℓ - 2 * log ℓ + log 2) ≤ 1 / 10 at hr₂
  have hr : (d : ℝ) / q ≤ ℓ := by linarith
  have hqd : q ≤ d := by
    have h := (le_div_iff₀ hqp).mp (show 1 ≤ (d : ℝ) / q by linarith)
    rw [one_mul] at h
    exact_mod_cast h
  -- The estimate ℓ³ ≤ d gives enough room for replacing q by q−2.
  have hc : ℓ ^ 3 ≤ (d : ℝ) := by
    apply (log_le_log_iff (by positivity) hd0).mp
    rw [log_pow]
    norm_num
    exact hhi
  have hdq := (div_le_iff₀ hqp).mp hr
  have hlarge : 4 * ℓ + 2 ≤ (q : ℝ) := by
    apply le_of_mul_le_mul_left _ hl0
    calc
      _ ≤ ℓ * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hl0.le
      _ = ℓ ^ 3 := by ring
      _ ≤ (d : ℝ) := hc
      _ ≤ ℓ * q := hdq
  have hq2 : (2 : ℝ) < q := by linarith
  have hqn : 2 < q := by exact_mod_cast hq2
  have hshift : (d : ℝ) / (q - 2) ≤ (d : ℝ) / q + 1/2 := by
    rw [div_le_iff₀ (by linarith : 0 < (q : ℝ) - 2)]
    nlinarith only [div_mul_cancel₀ (d : ℝ) hqp.ne', hr, hlarge]
  have hbase : (d : ℝ) / (2 * ℓ) ≤ (q : ℝ) - 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hdq, mul_le_mul_of_nonneg_left hq0 hl0.le]
  have hlog := log_le_log (by positivity) hbase
  rw [log_div hd0.ne' (by positivity), log_mul (by norm_num) hl0.ne'] at hlog
  change ℓ - (log 2 + log ℓ) ≤ log ((q : ℝ) - 1) at hlog
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hp : 0 < (q : ℝ) - 1 := by linarith
  have hmiss : 0 < 1 - 1 / ((q : ℝ) - 1) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  apply (log_le_log_iff (by norm_num) (mul_pos hp (pow_pos hmiss d))).mp
  apply le_trans _ (missed_lower hq2)
  linarith only [h₄, h₁, hlo, hshift, hlog, hr₂]

end PaperB.Draw84
#print axioms PaperB.Draw84.band_room
