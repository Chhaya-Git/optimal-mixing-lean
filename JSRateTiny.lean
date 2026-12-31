module
public import JSRate
public import JSGroupFinal

@[expose] public section

/-! If the exponential rate of all proper colourings is sufficiently
small, the absolute empty-core first-moment estimate already gives the
component obstruction. No lower bound on the number of colourings is needed. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1200000
variable {d q : ℕ}

theorem near_ratio157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    3/2 * log (d:ℝ) ≤ (d:ℝ)/q := by
  have H := coreWide hl h.1
  have hq := H.qp
  have hd : 0 < (d:ℝ) := H.eqn.symm ▸ mul_pos (by linarith only [H.low]) hq
  have ht := h.1.2.1
  have hqd : (q:ℝ) ≤ d :=
    (one_le_div hq).mp (by linarith only [ht,hl])
  have hu := h.1.2.2.trans (mul_le_mul_of_nonneg_left (log_le_log hq hqd) (by norm_num))
  have hlog := log_le_log (div_pos hd hq) hu
  rw [log_div hd.ne' hq.ne',log_mul (by norm_num : (2:ℝ) ≠ 0)
    (by linarith only [hl] : log (d:ℝ) ≠ 0)] at hlog
  linarith only [hlog,log_small141 hl,hl,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),near_gap157 h]

theorem near_penalty157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    32 < (q:ℝ)*(1/256*penalty150 d q) := by
  have H := coreWide hl h.1
  have hq := H.qp
  have hd : 0 < (d:ℝ) := H.eqn.symm ▸ mul_pos (by linarith only [H.low]) hq
  have ha : 1/15 ≤ JSCore.fraction d q := by
    have hgap : (q:ℝ)*log (d:ℝ)/d ≤ 2/3 := by
      rw [div_le_iff₀ hd]
      linarith only [(le_div_iff₀ hq).mp (near_ratio157 hl h)]
    unfold JSCore.fraction
    linarith only [hgap]
  have he : (q:ℝ)*(1/256*penalty150 d q) = (JSCore.fraction d q)^2*((d:ℝ)/q)/256 := by
    unfold JSCore.fraction penalty150
    field_simp
  rw [he]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2)
    (show 0 ≤ (d:ℝ)/q by positivity)
  linarith only [hh,h.1.2.1,hl]

theorem tiny157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hR : (q:ℝ)*allRate148 d q ≤ 32) :
    likely137 d (fun _ G => feasible140 G q → components140 G q) := by
  have hd : 0 < d := by
    by_contra! hh
    have h0 := Nat.eq_zero_of_le_zero hh
    rw [h0,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have hn : allRate148 d q - 1/256 * penalty150 d q < 0 :=
    sub_neg.mpr (lt_of_mul_lt_mul_left (hR.trans_lt (near_penalty157 hl h)) (Nat.cast_nonneg _))
  exact compare150 hd (saved150 (Peel.saving157 hd h.1) hn) (Or.inl le_rfl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.near_ratio157
#print axioms PaperB.Overlap107.near_penalty157
#print axioms PaperB.Overlap107.tiny157
