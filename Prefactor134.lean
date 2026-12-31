module
public import Full134
public import Integral134

@[expose] public section

/-! The exact Gaussian integral for the signed counts and the square of the return mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open MeasureTheory Filter
variable {ν : ProbabilityMeasure (space134 N)}

open Matrix

def signedCov134 (N : C → Finset C) (μ : marked118 C d → ℝ) :=
  cross134 μ (signed134 N) (signed134 N)

theorem Model120.zero_profile134 (H : Model120 N F D M μ) (hd : damped119 N μ) :
    profile133 N M μ 0 =
      (↑((√(2*Real.pi))^Fintype.card (reps118 N) / √(signedCov134 N μ).det) : ℂ) := by
  unfold profile133
  simp_rw [variance134]
  simp only [mulVec_zero,dotProduct_zero,mul_zero,add_zero]
  exact complex_integral134 _ (signed_pos134 N H.law hd)

theorem Model120.zero_target134 (H : Model120 N F D M μ) (hd : damped119 N μ) :
    (target133 N M μ 0).re =
      factor133 N d 1 M * (2 * ((√(2*Real.pi))^Fintype.card (reps118 N) /
        √(signedCov134 N μ).det)) / (2*Real.pi)^Fintype.card (reps118 N) := by
  rw [target133,H.zero_profile134 hd,←Complex.ofReal_re
    (factor133 N d 1 M * (2 * ((√(2*Real.pi))^Fintype.card (reps118 N) /
        √(signedCov134 N μ).det)) / (2*Real.pi)^Fintype.card (reps118 N))]
  push_cast
  rfl

theorem Model120.square_mass134 (H : Model120 N F D M μ) (hd : damped119 N μ) :
    (target133 N M μ 0).re^2 * (signedCov134 N μ).det =
      2 * ((d:ℝ)/M)^Fintype.card (reps118 N) := by
  have hp : 0 < (signedCov134 N μ).det := (signed_pos134 N H.law hd).det_pos
  have hb : 0 < 2*Real.pi := by positivity
  rw [H.zero_target134 hd,div_pow,mul_pow,factor_square133 N d M H.dp H.mp,
    mul_pow (2:ℝ) (_ / _),div_pow,sq_sqrt hp.le,
    pow_right_comm (√(2*Real.pi)) _ 2,sq_sqrt hb.le,
    mul_pow (2*Real.pi) ((d:ℝ)/M)]
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.zero_profile134
#print axioms PaperB.Overlap107.Model120.zero_target134
#print axioms PaperB.Overlap107.Model120.square_mass134
