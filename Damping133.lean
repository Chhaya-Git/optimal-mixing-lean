module
public import Main132

@[expose] public section

/-! A bounded real perturbation of the phase costs a quadratic error in
the squared absolute value of the characteristic function. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000

theorem cos_shift133 (x y : ℝ) : cos (x+y) ≤ (1+cos x)/2 + y^2/2 := by
  have he (t : ℝ) : cos t = 1-2*(sin (t/2))^2 := by
    have h := Real.cos_two_mul (t/2)
    rw [mul_div_cancel₀ t two_ne_zero] at h
    linarith only [h,sin_sq_add_cos_sq (t/2)]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x/2) ((x+y)/2)) 2
  rw [sq_abs,sq_abs] at hb
  rw [he (x+y),he x]
  linarith only [hb,sq_nonneg (sin (x/2) - 2*sin ((x+y)/2))]

theorem damping133 {A : Type} [Fintype A] {μ : A → ℝ} (hm : Law μ)
    (f g : A → ℝ) {R : ℝ} (hg : ∀ a, |g a| ≤ R) :
    ‖∑ a, (μ a:ℂ) * Complex.exp ((f a+g a) * Complex.I)‖^2 ≤
      (1 + ‖∑ a, (μ a:ℂ) * Complex.exp (f a * Complex.I)‖^2)/2 + 2*R^2 := by
  have hp (a b : A) : μ a * μ b * cos ((f a+g a)-(f b+g b)) ≤
      (μ a * μ b + μ a * μ b * cos (f a - f b))/2 + μ a * μ b * (2*R^2) := by
    have hd : |g a - g b| ≤ 2*R := (abs_sub _ _).trans
      (by linarith only [hg a,hg b])
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hs
    rw [show f a+g a-(f b+g b) = f a-f b + (g a-g b) by ring]
    have h : cos (f a-f b + (g a-g b)) ≤ (1+cos (f a-f b))/2 + 2*R^2 :=
      (cos_shift133 _ _).trans (by linarith only [hs])
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (hm.nn a) (hm.nn b))]
  simp only [←Complex.ofReal_add]
  rw [cos_pair119 μ (fun a => f a + g a), cos_pair119 μ f]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hp a b).trans ?_
  simp only [sum_add_distrib,←sum_div,←sum_mul,←mul_sum,hm.total,mul_one,one_mul,le_refl]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cos_shift133
#print axioms PaperB.Overlap107.damping133
