module
public import Main132
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Orthogonality of the integral characters on a translated fundamental
interval and on the product of finitely many such intervals. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset MeasureTheory
set_option maxHeartbeats 1700000

theorem integral_one133 (k : ℤ) :
    (∫ t in Set.Ioc (-(Real.pi/2)) (3*Real.pi/2), Complex.exp ((t:ℂ)*Complex.I) ^ k) =
      if k = 0 then (2*Real.pi:ℂ) else 0 := by
  have hab : -(Real.pi/2) ≤ 3*Real.pi/2 := by linarith [Real.pi_pos]
  rw [←intervalIntegral.integral_of_le hab]
  by_cases hk : k = 0
  · subst k
    simp only [zpow_zero,ite_true,intervalIntegral.integral_const,Complex.real_smul]
    push_cast
    ring
  rw [ite_eq_right hk]
  have hex (x : ℝ) : Complex.exp ((x:ℂ)*Complex.I) ^ k =
      Complex.exp (((k:ℂ)*Complex.I)*x) := by
    rw [←Complex.exp_int_mul]
    congr 1
    ring
  simp_rw [hex]
  have hn : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hn]
  have he : (k:ℂ)*Complex.I*((↑(3*Real.pi/2:ℝ)):ℂ) =
      (k:ℂ)*Complex.I*((↑(-(Real.pi/2):ℝ)):ℂ) + k*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,sub_self,zero_div]

theorem integral133 {B : Type} [Fintype B] (k : B → ℤ) :
    (∫ t in Set.pi Set.univ (fun _ : B => Set.Ioc (-(Real.pi/2)) (3*Real.pi/2)),
      ∏ b, Complex.exp ((t b:ℂ)*Complex.I) ^ k b) =
      if k = 0 then (2*Real.pi:ℂ)^Fintype.card B else 0 := by
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun b (x : ℝ) => Complex.exp ((x:ℂ)*Complex.I) ^ k b)]
  simp_rw [integral_one133]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk]
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hk
  exact prod_eq_zero (mem_univ b) (ite_eq_right hb)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.integral_one133
#print axioms PaperB.Overlap107.integral133
