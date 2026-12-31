module
public import Mass133
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! Completing the square in the antisymmetric coordinates separates
the shifted integral from the characteristic function of the remaining
symmetric coordinates. -/
noncomputable section
namespace PaperB.Overlap107
open Matrix MeasureTheory
set_option maxHeartbeats 1800000

variable {B : Type} [Fintype B] [DecidableEq B]

def schur134 (A C D : Matrix B B ℝ) := D - C.transpose * A⁻¹ * C

theorem square134 (A C D : Matrix B B ℝ) (hA : A.IsSymm) (hu : IsUnit A.det)
    (v t : B → ℝ) :
    v ⬝ᵥ (A *ᵥ v) + 2*(v ⬝ᵥ (C *ᵥ t)) + t ⬝ᵥ (D *ᵥ t) =
      (v + A⁻¹ *ᵥ (C *ᵥ t)) ⬝ᵥ (A *ᵥ (v + A⁻¹ *ᵥ (C *ᵥ t))) +
        t ⬝ᵥ (schur134 A C D *ᵥ t) := by
  let y := A⁻¹ *ᵥ (C *ᵥ t)
  have hy : A *ᵥ y = C *ᵥ t := by
    unfold y
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv A hu,one_mulVec]
  have hcross : y ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (C *ᵥ t) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hA.eq,hy,dotProduct_comm]
  have hlast : t ⬝ᵥ (schur134 A C D *ᵥ t) = t ⬝ᵥ (D *ᵥ t) - y ⬝ᵥ (C *ᵥ t) := by
    rw [schur134,sub_mulVec,dotProduct_sub,←mulVec_mulVec,←mulVec_mulVec,
      dotProduct_mulVec t C.transpose,vecMul_transpose,dotProduct_comm (C *ᵥ t)]
  change _ = (v + y) ⬝ᵥ (A *ᵥ (v + y)) + _
  rw [mulVec_add,hy,add_dotProduct,dotProduct_add,dotProduct_add,hcross,hlast]
  ring

theorem square_integral134 (A C D : Matrix B B ℝ) (hA : A.IsSymm) (hu : IsUnit A.det)
    (t : B → ℝ) :
    (∫ v : B → ℝ, Complex.exp
      (↑(-(v ⬝ᵥ (A *ᵥ v) + 2*(v ⬝ᵥ (C *ᵥ t)) + t ⬝ᵥ (D *ᵥ t))/2) : ℂ)) =
      Complex.exp (↑(-(t ⬝ᵥ (schur134 A C D *ᵥ t))/2) : ℂ) *
        ∫ v : B → ℝ, Complex.exp (↑(-(v ⬝ᵥ (A *ᵥ v))/2) : ℂ) := by
  rw [←integral_add_right_eq_self (fun v : B → ℝ =>
    Complex.exp (↑(-(v ⬝ᵥ (A *ᵥ v))/2) : ℂ)) (A⁻¹ *ᵥ (C *ᵥ t)),←integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [square134 A C D hA hu, ←Complex.exp_add, ←Complex.ofReal_add]
  congr 2
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.square134
#print axioms PaperB.Overlap107.square_integral134
