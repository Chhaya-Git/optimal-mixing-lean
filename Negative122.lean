module
public import ComplexBounds121

@[expose] public section

/-! A small imaginary part gives a positive real power unless the
power is so large that Gaussian damping already controls its modulus. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1700000

theorem minor122 {ε : ℝ} {z : ℂ} {n : ℕ} (h : Real.sqrt (‖z‖^n) ≤ ε) :
    -(ε * Real.sqrt (‖z‖^n)) ≤ (z^n).re := by
  have h₁ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (‖z‖^n))
  rw [←sq,Real.sq_sqrt (by positivity)] at h₁
  have h₂ := (abs_le.mp (Complex.abs_re_le_norm (z^n))).1
  rw [norm_pow] at h₂
  exact (neg_le_neg h₁).trans h₂

theorem negative122 {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : ℝ) (z : ℂ) (n : ℕ), 0 ≤ x → x ≤ r →
      1 - (A*x)^2 ≤ z.re → |z.im| ≤ (A*x)^3 → ‖z‖ ≤ Real.exp (-c*x^2) →
      -(ε * Real.sqrt (‖z‖^n)) ≤ (z^n).re := by
  refine ⟨min (1/(2*A)) (c*ε^2/(10*A^3)),by positivity,?_⟩
  intro x z n hx hr hreal him hnorm
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr
  rcases le_total ((n:ℝ)*|z.im|) (1/10) with h|h
  · have hax : A*x ≤ 1/2 := by
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp hr₁]
    have hz : 1/2 ≤ z.re := by
      linarith only [hreal,pow_le_pow_left₀ (mul_nonneg hA.le hx) hax 2]
    refine le_trans ?_ (positive_re121 hz h)
    have hp : 0 < z.re := by linarith only [hz]
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hh : 1/10 ≤ (n:ℝ)*(A*x)^3 :=
    h.trans (mul_le_mul_of_nonneg_left him (by positivity))
  have hb : x*(10*A^3) ≤ c*ε^2 := (le_div_iff₀ (by positivity)).mp hr₂
  have hsize : 1 ≤ (n:ℝ)*(c*x^2)*ε^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hb (show 0 ≤ (n:ℝ)*x^2 by positivity)]
  apply minor122
  rw [Real.sqrt_le_iff]
  refine ⟨he.le,(pow_le_pow_left₀ (norm_nonneg _) hnorm n).trans ?_⟩
  rw [←Real.exp_nat_mul,neg_mul,mul_neg,Real.exp_neg,←one_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hsize,mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((n:ℝ)*(c*x^2))) (sq_nonneg ε),sq_nonneg ε]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.minor122
#print axioms PaperB.Overlap107.negative122
