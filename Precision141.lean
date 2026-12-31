module
public import Round140

@[expose] public section

/-! Rounding a palette inside a shrinking transition band. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000
variable {d : ℕ}

private theorem pos141 (hl : 10^36 ≤ log (d:ℝ)) : 0 < (d:ℝ) := by
  by_contra! h
  rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hl
  norm_num at hl

theorem precision141 (hl : 10^36 ≤ log (d:ℝ)) :
    1000*(log (d:ℝ))^4/d ≤ 1/log (d:ℝ) := by
  have hd := pos141 hl
  have hp : 0 < log (d:ℝ) := by linarith only [hl]
  have h := MarginU50.power hl (by decide : 5 ≤ 100)
  rw [exp_log hd] at h
  rw [div_le_div_iff₀ hd hp]
  linarith only [h,hd]

theorem log_small141 {ℓ : ℝ} (hl : 10^36 ≤ ℓ) : 10^6*log ℓ ≤ ℓ := by
  have hp : 0 < ℓ := by linarith only [hl]
  have h := log_le_sub_one_of_pos (show 0 < ℓ/(2000000) by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  linarith only [hl,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000000)]

theorem ceiling141 (hl : 10^36 ≤ log (d:ℝ)) {x : ℝ} (hx : |x| ≤ 1/10) :
    ∃ q : ℕ, 2 ≤ q ∧
      x-1/(log (d:ℝ))^2 ≤ (d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2) ∧
      (d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2) ≤ x := by
  let u := log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 + x
  obtain ⟨hq,hlo,hhi⟩ := ceiling140 (u:=u) hl (by unfold u; rwa [add_sub_cancel_left])
  have hd := pos141 hl
  have hp : 0 < log (d:ℝ) := by linarith only [hl]
  have he : (log (d:ℝ))^2/d ≤ 1/(log (d:ℝ))^2 := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have h := MarginU50.power hl (by decide : 4 ≤ 100)
    rw [exp_log hd] at h
    linarith only [h,hd]
  refine ⟨⌈(d:ℝ)/u⌉₊,hq,?_,?_⟩
  · unfold u at *
    linarith only [hlo,he]
  unfold u at *
  linarith only [hhi]

theorem round141 (hl : 10^36 ≤ log (d:ℝ)) :
    ∃ q : ℕ, 2 ≤ q ∧
      3*log (log (d:ℝ))/log d ≤ (d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2) ∧
      (d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2) ≤ 4*log (log (d:ℝ))/log d := by
  have hp : 0 < log (d:ℝ) := by linarith only [hl]
  have hn := log_nonneg (show 1 ≤ log (d:ℝ) by linarith only [hl])
  have hx : |4*log (log (d:ℝ))/log d| ≤ 1/10 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hp]
    linarith only [log_small141 hl,hl]
  obtain ⟨q,hq,hlo,hhi⟩ := ceiling141 hl hx
  refine ⟨q,hq,le_trans ?_ hlo,hhi⟩
  have hh := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hp) hp.le
  rw [sub_mul,one_mul,inv_mul_cancel₀ hp.ne'] at hh
  field_simp
  linarith only [hl,hh]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.precision141
#print axioms PaperB.Overlap107.log_small141
#print axioms PaperB.Overlap107.ceiling141
#print axioms PaperB.Overlap107.round141
