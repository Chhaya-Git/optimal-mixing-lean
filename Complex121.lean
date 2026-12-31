module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The complex phase is controlled relative to the real product.
The difference of powers estimate retains the real part to power n,
even if that quantity is very small. -/
noncomputable section
namespace PaperB.Overlap107
set_option maxHeartbeats 1500000

theorem norm_pow_diff121 (z w : ℂ) (n : ℕ) :
    ‖z^n-w^n‖ ≤ (‖w‖+‖z-w‖)^n - ‖w‖^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : ‖z‖ ≤ ‖w‖ + ‖z-w‖ := by
      simpa only [add_sub_cancel] using (norm_add_le w (z-w))
    rw [show z^(n+1)-w^(n+1) = z^n*(z-w) + (z^n-w^n)*w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    refine (add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))).trans_eq ?_
    ring

theorem norm_im_diff121 (z : ℂ) : ‖z - (z.re:ℂ)‖ = |z.im| := by
  rw [show z - (z.re:ℂ) = (z.im:ℂ)*Complex.I by
    rw [sub_eq_iff_eq_add',Complex.re_add_im]]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]

theorem relative121 {z : ℂ} {n : ℕ} (hr : 1/2 ≤ z.re)
    (hi : (n:ℝ)*|z.im| ≤ 1/10) :
    |(z^n).re - z.re^n| ≤ (1/2)*z.re^n := by
  have hp : 0 < z.re := by linarith only [hr]
  have hu : (n:ℝ)*(|z.im|/z.re) ≤ 1/5 := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [hr,hi]
  have he : Real.exp ((n:ℝ)*(|z.im|/z.re)) ≤ 3/2 := by
    refine (Real.exp_le_exp.mpr hu).trans ?_
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(1/5)))
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [Real.add_one_le_exp (-(1/5))]
  have ha : z.re+|z.im| ≤ z.re * Real.exp (|z.im|/z.re) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|z.im|/z.re)) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one,add_comm] at h
    exact h
  have hs := norm_pow_diff121 z (z.re:ℂ) n
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_im_diff121] at hs
  have h := pow_le_pow_left₀ (by positivity) ha n
  rw [mul_pow,←Real.exp_nat_mul] at h
  have h' := (Complex.abs_re_le_norm _).trans hs
  rw [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re] at h'
  linarith only [h',h,mul_le_mul_of_nonneg_left he (pow_nonneg hp.le n)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.norm_pow_diff121
#print axioms PaperB.Overlap107.norm_im_diff121
#print axioms PaperB.Overlap107.relative121
