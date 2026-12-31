module
public import TiltCells107

@[expose] public section

/-! Set the threshold to q raised to the power −1/8. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q : ℕ}

theorem tilt_threshold (hq : (100:ℝ)^8 ≤ q) :
    4/(q:ℝ) ≤ (q:ℝ)^(-(1/8):ℝ) ∧ (q:ℝ)^(-(1/8):ℝ) ≤ 1/100 := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have h : 100 ≤ (q:ℝ)^(1/8:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (by positivity),log_rpow hp]
    have hv := log_le_log (by norm_num : (0:ℝ) < 100^8) hq
    rw [log_pow] at hv
    norm_num at hv
    linarith only [hv]
  constructor
  · rw [div_le_iff₀ hp,←rpow_add_one hp.ne']
    exact le_trans (by linarith only [h] : 4 ≤ (q:ℝ)^(1/8:ℝ))
      (rpow_le_rpow_of_exponent_le (by linarith only [hq]) (by norm_num))
  · rw [rpow_neg hp.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h

theorem tilt_price (hq : 0 < (q:ℝ)) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) :
    c*((q:ℝ)-1)*h/((q:ℝ)^(-(1/8):ℝ))^2 ≤ c*(q:ℝ)^(5/4:ℝ)*h := by
  have he : (q:ℝ)^(5/4:ℝ) * ((q:ℝ)^(-(1/8):ℝ))^2 = q := by
    rw [sq,← rpow_add hq,← rpow_add hq]
    norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hc hh,congrArg (fun u : ℝ => c*u*h) he]

theorem tilt_rate (hq : (100:ℝ)^8 ≤ q) {r : ℝ} (hr : r ≤ 2*log (q:ℝ)) :
    r*(q:ℝ)^(-(1/8):ℝ) ≤ 1 := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have hy : 100 ≤ (q:ℝ)^(1/8:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (by positivity),log_rpow hp]
    have hv := log_le_log (by norm_num : (0:ℝ) < 100^8) hq
    rw [log_pow] at hv
    norm_num at hv
    linarith only [hv]
  have h₂ : log 2 ≤ 5/6 := by
    have he : log 2 = log (3/2) + log (4/3) := by
      rw [←log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]
  have h := log_le_sub_one_of_pos
    (show 0 < (q:ℝ)^(1/8:ℝ)/(2^6) by positivity)
  rw [log_div (by positivity) (by norm_num),log_pow,log_rpow hp] at h
  norm_num at h
  rw [rpow_neg hp.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [hr,h,hy,h₂]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt_threshold
#print axioms PaperB.Overlap107.tilt_price
#print axioms PaperB.Overlap107.tilt_rate
