module
public import Defs144

@[expose] public section

/-! A logarithmic bound on average list size forces the entropy
tensorisation constant to grow at least as log d / log log d. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter Results110
set_option maxHeartbeats 1500000

theorem ratio144 {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, Q d q → ∀ K : ℝ, 0 ≤ K →
      log (q:ℝ) ≤ K * log (C * log (d:ℝ)) →
      (1-ε) * log (d:ℝ) / log (log (d:ℝ)) ≤ K := by
  have hl : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun d : ℕ => log (log (d:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hl
  have hz : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have he' : 0 < ε/2 := half_pos he
  filter_upwards [eventually_gt_atTop 0,hl.eventually (eventually_gt_atTop 0),
    hu.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (log C / (ε/2))),
    (hz.comp hl).eventually (gt_mem_nhds he')] with d hd hdl hdd hC hε
  intro q hq K hk hK
  obtain ⟨hq,_,h⟩ := hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hr : (d:ℝ)/q ≤ log (d:ℝ) := by
    rcases h with h|h
    · linarith only [hl2,hdd,h]
    · linarith only [hl2,hdd,(abs_le.mp h.1).2]
  have hlog := log_le_log (div_pos (Nat.cast_pos.mpr hd) hp) hr
  rw [log_div (Nat.cast_pos.mpr hd).ne' hp.ne'] at hlog
  have h1 : log (log (d:ℝ)) ≤ ε/2 * log (d:ℝ) :=
    ((div_lt_iff₀ hdl).mp hε).le
  have h2 : log C ≤ log (log (d:ℝ)) * (ε/2) := (div_le_iff₀ he').mp hC
  rw [log_mul (zero_lt_one.trans_le hc).ne' hdl.ne'] at hK
  apply (div_le_iff₀ (zero_lt_one.trans_le hdd)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε/2 by positivity)
  linarith only [hlog,h1,hK,mul_le_mul_of_nonneg_left h2 hk,
    mul_nonneg (sq_nonneg ε) hdl.le]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ratio144
