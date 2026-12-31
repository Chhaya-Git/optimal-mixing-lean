module
public import Main132
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! Determinant of the signed covariance correction by elimination of
the first diagonal block. -/
noncomputable section
namespace PaperB.Overlap107
open Matrix
set_option maxHeartbeats 1700000

variable {B : Type} [Fintype B] [DecidableEq B]

theorem block133 (A C D : Matrix B B ℝ) (hA : IsUnit A.det) :
    let G := D - C.transpose * A⁻¹ * C
    (Matrix.fromBlocks A C (-C.transpose) ((2:ℝ) • (1:Matrix B B ℝ) - D)).det =
      A.det * (2:ℝ)^Fintype.card B * (1 - (1/2:ℝ) • G).det := by
  intro G
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hs : (2:ℝ) • (1:Matrix B B ℝ) - D - (-C.transpose) * A⁻¹ * C =
      (2:ℝ) • (1 - (1/2:ℝ) • G) := by
    rw [smul_sub,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,neg_mul,neg_mul]
    unfold G
    abel
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hs, Matrix.det_smul, mul_assoc]

theorem covariance_block133 (A C D : Matrix B B ℝ) :
    1 - (Matrix.fromBlocks (-1 : Matrix B B ℝ) 0 0 (1 : Matrix B B ℝ)) *
      (Matrix.fromBlocks A C C.transpose D - 1) =
      Matrix.fromBlocks A C (-C.transpose) ((2:ℝ) • (1:Matrix B B ℝ) - D) := by
  have he : (1 : Matrix (B ⊕ B) (B ⊕ B) ℝ) = Matrix.fromBlocks
      (1 : Matrix B B ℝ) 0 0 (1 : Matrix B B ℝ) := Matrix.fromBlocks_one.symm
  rw [he]
  simp only [sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add,
    Matrix.fromBlocks_multiply,neg_zero,neg_mul,zero_mul,one_mul,add_zero,
    zero_add,neg_neg,two_smul]
  congr 1 <;> abel

theorem block_det133 (A C D : Matrix B B ℝ) (hA : IsUnit A.det) :
    let G := D - C.transpose * A⁻¹ * C
    let P := Matrix.fromBlocks (-1 : Matrix B B ℝ) 0 0 (1 : Matrix B B ℝ)
    let S := Matrix.fromBlocks A C C.transpose D
    (1 - P * (S - 1)).det = A.det * (2:ℝ)^Fintype.card B *
      (1 - (1/2:ℝ) • G).det := by
  dsimp only
  rw [covariance_block133,block133 A C D hA]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.block133
#print axioms PaperB.Overlap107.covariance_block133
#print axioms PaperB.Overlap107.block_det133
