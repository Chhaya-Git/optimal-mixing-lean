module
public import Square134
public import Rotate133

@[expose] public section

/-! Scaling the signed coordinates rescales their determinant but
leaves the Schur complement on the symmetric coordinates unchanged. -/
noncomputable section
namespace PaperB.Overlap107
open Matrix
set_option maxHeartbeats 1700000

variable {B : Type} [Fintype B] [DecidableEq B]

theorem scaled_schur134 (A C D : Matrix B B ℝ) (s : ℝ)
    (hs : 0 < s) (hA : IsUnit A.det) :
    schur134 ((s^2) • A) (s • C) D = schur134 A C D := by
  let : Invertible (s^2) := invertibleOfNonzero (by positivity)
  have hc : s * (s^2)⁻¹ * s = 1 := by field_simp
  rw [schur134,schur134,Matrix.transpose_smul,Matrix.inv_smul A _ hA,invOf_eq_inv,
    Matrix.smul_mul,Matrix.mul_smul C.transpose,smul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,one_smul]

theorem scaled_block134 (T : Matrix (B ⊕ B) (B ⊕ B) ℝ) (A C D : Matrix B B ℝ) (s : ℝ)
    (hs : 0 < s) (hA : IsUnit A.det)
    (he : rotate133 B * T * (rotate133 B).transpose =
      Matrix.fromBlocks ((s^2) • A) (s • C) (s • C.transpose) D) :
    (1 - flip133 B * (T - 1)).det = (2*s^2)^Fintype.card B * A.det *
      (1 - (1/2:ℝ) • schur134 A C D).det := by
  have hu : IsUnit ((s^2) • A).det := by
    rw [Matrix.det_smul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (by positivity)) hA
  rw [←Matrix.transpose_smul] at he
  rw [rotate_block133 T _ _ _ he hu,Matrix.det_smul,
    ←scaled_schur134 A C D s hs hA,schur134,mul_pow]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scaled_schur134
#print axioms PaperB.Overlap107.scaled_block134
