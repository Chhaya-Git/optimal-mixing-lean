module
public import SpacingSpacing140

@[expose] public section

/- Joint source Density84.lean from lean84, renaming local imports for the combined replay. -/
noncomputable section
namespace PaperB.Draw84
open Real

/-- The ratio x/log x increases once log x reaches one. -/
private lemma div_log_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hlog : 1 ≤ log x) : x / log x ≤ y / log y := by
  have hy := hx.trans_le hxy
  have hxlog : 0 < log x := by linarith
  have hylog := hxlog.trans_le (log_le_log hx hxy)
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y / x), mul_div_cancel₀ y hx.ne', mul_one] at hm
  apply (div_le_div_iff₀ hxlog hylog).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hlog)]

/-- Every candidate degree up to D in the indicated regime has a
distinct positive palette size, at most the integer part of 2D/log D. -/
theorem count_degrees_bound (D : ℕ) (DS : Finset ℕ) (hD : 100 ≤ log (D:ℝ))
    (h : ∀ d ∈ DS, d ≤ D ∧ 0 < d ∧ 100 ≤ log (d:ℝ) ∧
      ∃ q : ℕ, Candidate d q ∧ log (d:ℝ) / 2 ≤ (d:ℝ) / q) :
    (DS.card:ℝ) ≤ 2 * (D:ℝ) / log (D:ℝ) := by
  let Q := Finset.Icc 1 ⌊2 * (D:ℝ) / log (D:ℝ)⌋₊
  have hs (d : ℕ) (hd : d ∈ DS) : ∃ q ∈ Q, Candidate d q := by
    obtain ⟨hle, hpos, hdlog, q, hc, hq⟩ := h d hd
    have hq1 : 1 ≤ q := by
      have := hc.1.1
      omega
    have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlog : 0 < log (d:ℝ) := by linarith
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor ?_⟩, hc⟩
    have hm := div_log_mono (x := (d:ℝ)) (y := (D:ℝ))
      (by exact_mod_cast hpos) (by exact_mod_cast hle) (by linarith)
    calc
      (q:ℝ) ≤ 2 * (d:ℝ) / log (d:ℝ) := by
        apply (le_div_iff₀ hlog).mpr
        linarith [(le_div_iff₀ hq0).mp hq]
      _ ≤ 2 * (D:ℝ) / log (D:ℝ) := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hm (by norm_num)
  have hcount := count_degrees DS Q hs
  unfold Q at hcount
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcount
  have hlog : 0 < log (D:ℝ) := by linarith
  exact le_trans (Nat.cast_le.mpr hcount) (Nat.floor_le (by positivity))

end PaperB.Draw84
#print axioms PaperB.Draw84.count_degrees_bound
