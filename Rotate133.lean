module
public import Block133

@[expose] public section

/-! Pass from the two directions of an edge to its antisymmetric and
symmetric coordinates. The flip is negative on the former and positive
on the latter. -/
noncomputable section
namespace PaperB.Overlap107
open Matrix Real
set_option maxHeartbeats 1700000

variable (B : Type) [DecidableEq B]

def rotate133 : Matrix (B ⊕ B) (B ⊕ B) ℝ :=
  (1 / √(2:ℝ)) • Matrix.fromBlocks (1 : Matrix B B ℝ) (-1) 1 (1 : Matrix B B ℝ)

def flip133 : Matrix (B ⊕ B) (B ⊕ B) ℝ :=
  Matrix.fromBlocks (0 : Matrix B B ℝ) 1 1 (0 : Matrix B B ℝ)

def sign133 : Matrix (B ⊕ B) (B ⊕ B) ℝ :=
  Matrix.fromBlocks (-1 : Matrix B B ℝ) 0 0 (1 : Matrix B B ℝ)

variable [Fintype B]

theorem orthogonal133 : rotate133 B * (rotate133 B).transpose = 1 := by
  have he (X : Matrix B B ℝ) :
      ((1 / √(2:ℝ)) * (1 / √(2:ℝ))) • (X+X) = X := by
    rw [←two_smul ℝ X,smul_smul,div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold rotate133
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp only [Matrix.transpose_neg, Matrix.transpose_one, neg_mul, mul_neg, Matrix.one_mul,
    neg_neg, add_neg_cancel, he, smul_zero,Matrix.fromBlocks_one]

theorem orthogonal_rev133 : (rotate133 B).transpose * rotate133 B = 1 :=
  mul_eq_one_comm.mp (orthogonal133 B)

theorem diagonalize133 : rotate133 B * flip133 B * (rotate133 B).transpose = sign133 B := by
  have h : rotate133 B * flip133 B = sign133 B * rotate133 B := by
    unfold rotate133 flip133 sign133
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp
  rw [h, Matrix.mul_assoc, orthogonal133, Matrix.mul_one]

variable {B}

theorem rotate_det133 (T : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    (rotate133 B * T * (rotate133 B).transpose).det = T.det := by
  rw [Matrix.det_mul, Matrix.det_mul,mul_right_comm,←Matrix.det_mul,
    orthogonal133,Matrix.det_one,one_mul]

theorem rotate_factor133 (T : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    (1 - flip133 B * (T - 1)).det =
      (1 - sign133 B * (rotate133 B * T * (rotate133 B).transpose - 1)).det := by
  rw [←rotate_det133 (1 - flip133 B * (T - 1)), ←diagonalize133]
  have h (X : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
      (rotate133 B).transpose * (rotate133 B * X) = X := by
    rw [← Matrix.mul_assoc,orthogonal_rev133,Matrix.one_mul]
  simp only [mul_sub,sub_mul,Matrix.mul_one,Matrix.mul_assoc,
    h,orthogonal133]

theorem rotate_block133 (T : Matrix (B ⊕ B) (B ⊕ B) ℝ) (A C D : Matrix B B ℝ)
    (he : rotate133 B * T * (rotate133 B).transpose = Matrix.fromBlocks A C C.transpose D)
    (hA : IsUnit A.det) :
    (1 - flip133 B * (T - 1)).det =
      A.det * (2:ℝ)^Fintype.card B * (1 - (1/2:ℝ) • (D - C.transpose * A⁻¹ * C)).det := by
  rw [rotate_factor133,he]
  exact block_det133 A C D hA

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rotate_block133
#print axioms PaperB.Overlap107.orthogonal133
#print axioms PaperB.Overlap107.orthogonal_rev133
#print axioms PaperB.Overlap107.diagonalize133
#print axioms PaperB.Overlap107.rotate_det133
#print axioms PaperB.Overlap107.rotate_factor133
