module
public import Peak118
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Near the origin, pair a characteristic function with its conjugate
and apply Jordan's inequality to the phase differences. -/
noncomputable section
open scoped Classical ComplexConjugate Real
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {A : Type} [Fintype A] {μ : A → ℝ}

theorem cos_damping119 {t : ℝ} (ht : |t| ≤ π) :
    Real.cos t ≤ 1 - t^2/5 := by
  have h : 1/5 ≤ 2/π^2 := by
    rw [le_div_iff₀ (pow_pos pi_pos 2)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
  exact (cos_le_one_sub_mul_cos_sq ht).trans (sub_le_sub_left
    (by linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t)]) 1)

theorem cos_pair119 (μ f : A → ℝ) :
    ‖∑ a, (μ a:ℂ) * Complex.exp (f a * Complex.I)‖^2 =
      ∑ a, ∑ b, μ a * μ b * Real.cos (f a - f b) := by
  let z := ∑ a, (μ a:ℂ) * Complex.exp (f a * Complex.I)
  have hz : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.sq_norm,Complex.mul_conj,Complex.ofReal_re]
  rw [hz]
  unfold z
  simp only [map_sum,sum_mul_sum,Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,mul_mul_mul_comm,←Complex.exp_add,←sub_eq_add_neg,
    ←sub_mul,←Complex.ofReal_sub,←Complex.ofReal_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re]

theorem damping119 (hm : Law μ) (f : A → ℝ) (hf : ∀ a, 0 < μ a → |f a| ≤ 1/2) :
    ‖∑ a, (μ a:ℂ) * Complex.exp (f a * Complex.I)‖ ≤
      Real.exp (-(∑ a, ∑ b, μ a*μ b*(f a - f b)^2)/10) := by
  let V := ∑ a, ∑ b, μ a*μ b*(f a - f b)^2
  have hp (a b : A) : μ a * μ b * Real.cos (f a - f b) ≤
      μ a * μ b - μ a * μ b * (f a - f b)^2/5 := by
    rcases (hm.nn a).eq_or_lt with ha|ha
    · simp [←ha]
    rcases (hm.nn b).eq_or_lt with hb|hb
    · simp [←hb]
    have ht : |f a - f b| ≤ π := (abs_sub _ _).trans
      (by linarith only [hf a ha,hf b hb,pi_gt_three])
    have hh := mul_le_mul_of_nonneg_left (cos_damping119 ht) (mul_pos ha hb).le
    linarith only [hh]
  refine (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp ?_
  rw [cos_pair119,←Real.exp_nat_mul]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hp a b).trans ?_
  simp only [sum_sub_distrib,←sum_div,←mul_sum,hm.total,mul_one]
  change 1 - V/5 ≤ Real.exp ((↑(2:ℕ):ℝ) * (-V/10))
  refine le_trans ?_ (Real.add_one_le_exp _)
  push_cast
  linarith

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cos_damping119
#print axioms PaperB.Overlap107.cos_pair119
#print axioms PaperB.Overlap107.damping119
