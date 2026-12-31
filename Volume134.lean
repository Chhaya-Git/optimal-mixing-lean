module
public import Conjugate134
public import Directed134
public import Ellipsoid134

@[expose] public section

/-! The determinant of the directed covariance gives the exact constant of the local weighted moment. -/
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

def directedCov134 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  cross134 μ (directedStep134 N M) (directedStep134 N M)

theorem Model120.volume134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) :
    (constant134 N M μ)^2 *
      (1 - flip133 (reps118 N) * (directedCov134 N M μ - 1)).det = 2 := by
  let s := (√(2*(d:ℝ)/M))⁻¹
  have hM := H.mp
  have hD := H.dp
  have hs : 0 < s := by unfold s; positivity
  have hk : 2*s^2 * ((d:ℝ)/M) = 1 := by
    rw [show s = (√(2*(d:ℝ)/M))⁻¹ from rfl,inv_pow,sq_sqrt (by positivity)]
    field_simp
  have he := conjugate134 μ (directedStep134 N M) (signed134 N) (symmetricStep133 N M)
    s (fun p => directed_rotate134 N M p H.dp H.mp)
  rw [directedCov134,scaled_block134 _ _ _ _ s hs (signed_unit134 N H.law hd) he]
  change (constant134 N M μ)^2 * ((2*s^2)^Fintype.card (reps118 N) *
    (signedCov134 N μ).det * residualDet134 (residual134 N M μ)) = 2
  rw [mul_assoc ((2*s^2)^_),mul_left_comm,←mul_assoc ((constant134 N M μ)^2),
    H.det134 hp hd,mul_left_comm _ 2,←mul_pow,hk,one_pow,mul_one]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.volume134
