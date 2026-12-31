module
public import Complex121

@[expose] public section

/-! Additive and relative forms for a power of the characteristic
function. The trigonometric estimates hold for all real arguments. -/
noncomputable section
namespace PaperB.Overlap107
set_option maxHeartbeats 1500000

theorem power_gap121 {z : ℂ} {ε : ℝ} (hz : ‖z‖ ≤ 1) (hi : |z.im| ≤ ε) (n : ℕ) :
    |(z^n).re - z.re^n| ≤ (n:ℝ)*ε := by
  suffices ht : ‖z^n-(z.re:ℂ)^n‖ ≤ (n:ℝ)*ε by
    have h := (Complex.abs_re_le_norm _).trans ht
    rw [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re] at h
    exact h
  have hw : ‖(z.re:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    let w := (z.re:ℂ)
    rw [show z^(n+1)-w^(n+1) = z^n*(z-w) + (z^n-w^n)*w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hz)).trans ((norm_im_diff121 z).le.trans hi))
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih)

theorem positive_re121 {z : ℂ} {n : ℕ} (hr : 1/2 ≤ z.re)
    (hi : (n:ℝ)*|z.im| ≤ 1/10) :
    (1/2)*z.re^n ≤ (z^n).re := by
  linarith only [(abs_le.mp (relative121 hr hi)).1]

theorem sin_bound121 (s : ℝ) : |Real.sin s - s| ≤ |s|^3 := by
  rw [abs_sub_comm]
  exact (Real.abs_sub_sin_le s).trans (by linarith only [show 0 ≤ |s|^3 by positivity])

theorem cos_bound121 (s : ℝ) : 1-s^2 ≤ Real.cos s := by
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=s),sq_nonneg s]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.power_gap121
#print axioms PaperB.Overlap107.positive_re121
#print axioms PaperB.Overlap107.sin_bound121
#print axioms PaperB.Overlap107.cos_bound121
