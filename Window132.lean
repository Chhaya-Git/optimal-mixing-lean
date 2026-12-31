module
public import Main131

@[expose] public section

/-! The cubic Taylor error vanishes throughout the logarithmic window.
The logarithmic Stirling remainder is uniform for all linear-size cells. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000

theorem cubic132 : Tendsto (fun n : ℕ => (n:ℝ)*(window117 n)^3) atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ) / (n:ℝ)^(1/6:ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hp := ht.pow 3
  rw [zero_pow (by decide : (3:ℕ) ≠ 0)] at hp
  refine hp.congr fun n => ?_
  have he : ((n:ℝ)^(1/6:ℝ))^3 = √(n:ℝ) := by
    rw [sqrt_eq_rpow,show (1/2:ℝ) = (1/6:ℝ)*(↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
  rw [div_pow,he,pow_succ (window117 n) 2,←mul_assoc,window_square117,window117]
  ring

theorem uniform_rem132 {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, a*n ≤ k → |rem120 k - Real.log (2*Real.pi)/2| < η := by
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp stirling120 η hη)
  have ht : Tendsto (fun n : ℕ => a * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  filter_upwards [ht.eventually (eventually_ge_atTop (k₀:ℝ))] with n hn
  intro k he
  rw [←Real.dist_eq]
  exact hk k (Nat.cast_le.mp (hn.trans he))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cubic132
#print axioms PaperB.Overlap107.uniform_rem132
