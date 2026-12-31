module
public import Mass133

@[expose] public section

/-! Damping rules out a null direction for the signed increments.
Otherwise the Fourier transform would equal one along that direction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1700000

theorem strict134 {C : Type} [Fintype C] {d : ℕ}
    (N : C → Finset C) {μ : marked118 C d → ℝ} (hm : Law μ) (hd : damped119 N μ)
    (v : reps118 N → ℝ) (hv : v ≠ 0) :
    0 < ∑ p, μ p * (angle119 v p)^2 := by
  by_contra! h
  obtain ⟨c,r,hc,hr,hd'⟩ := hd
  let a := r/‖v‖
  let u := a • v
  have hu : ‖u‖ = r := by
    have hp := norm_pos_iff.mpr hv
    rw [show u = a • v from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < a by unfold a; positivity)]
    exact div_mul_cancel₀ _ hp.ne'
  have hdamp := hd' μ hm (fun p => by linarith only [hm.nn p]) u hu.le
  have he : series118 N μ (fun e => Complex.exp (u e * Complex.I)) = 1 := by
    rw [angle_eq119]
    have htotal : ∑ p, (μ p:ℂ) = 1 := by rw [←Complex.ofReal_sum,hm.total,Complex.ofReal_one]
    refine Eq.trans ?_ htotal
    refine sum_congr rfl fun p hp => ?_
    rcases (hm.nn p).eq_or_lt with hz|hz
    · simp [←hz]
    have hle : μ p * (angle119 v p)^2 ≤ 0 :=
      (single_le_sum (f:=fun w => μ w * (angle119 v w)^2)
        (fun w _ => mul_nonneg (hm.nn w) (sq_nonneg _)) hp).trans h
    have hzero : angle119 v p = 0 := by
      by_contra hne
      exact (not_lt.mpr hle) (mul_pos hz (sq_pos_of_ne_zero hne))
    have hs : angle119 u p = a * angle119 v p := by
      simp only [angle119,u,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
    simp [hs,hzero]
  rw [he,norm_one,hu] at hdamp
  exact (not_lt.mpr hdamp) (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (sq_pos_of_pos hr)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.strict134
