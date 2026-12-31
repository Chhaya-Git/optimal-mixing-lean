module
public import Rank134
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! Separate the interaction term from the two single-coordinate terms
in the determinant for pairs. Each constant coordinate can be removed
by the rectangular determinant identity. -/
noncomputable section
open scoped Kronecker
namespace PaperB.Overlap107
open Matrix Finset
set_option maxHeartbeats 1800000

variable {B : Type} [Fintype B] [DecidableEq B]

private theorem det_separate134 (U V : Matrix B B ℝ) (a : ℝ) (h : U*V = 0) :
    (1 - a • (U+V)).det = (1 - a • U).det * (1 - a • V).det := by
  rw [←det_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,h,smul_zero,smul_zero,smul_add]
  congr 1
  abel

theorem tensor134 (S P : Matrix B B ℝ) (a : ℝ) (hs : S*P = 0) (hp : P*S = 0) :
    (1 - a • (((S+P) ⊗ₖ (S+P)) - P ⊗ₖ P)).det =
      (1 - a • (S ⊗ₖ S)).det * (1 - a • (S ⊗ₖ P)).det * (1 - a • (P ⊗ₖ S)).det := by
  have h1 : (S ⊗ₖ S) * (S ⊗ₖ P) = 0 := by
    rw [←mul_kronecker_mul,hs,kronecker_zero]
  have h2 : (S ⊗ₖ S + S ⊗ₖ P) * (P ⊗ₖ S) = 0 := by
    rw [Matrix.add_mul,←mul_kronecker_mul,hs,zero_kronecker,zero_add,
      ←mul_kronecker_mul,hp,kronecker_zero]
  rw [add_kronecker,kronecker_add,kronecker_add,←add_assoc,add_sub_cancel_right,
    det_separate134 _ _ _ h2,det_separate134 _ _ _ h1]

theorem tensor_right134 [Nonempty B] (S : Matrix B B ℝ) (a : ℝ) :
    (1 - a • (S ⊗ₖ uniform134 B)).det = (1 - a • S).det := by
  let L : Matrix (B × B) B ℝ := Matrix.of fun i j => if i.1 = j then 1 else 0
  let R : Matrix B (B × B) ℝ := Matrix.of fun i j => S i j.1 / (Fintype.card B:ℝ)
  have hl : L * R = S ⊗ₖ uniform134 B := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [L,R,Matrix.mul_apply,uniform134,div_eq_mul_inv]
  have hr : R * L = S := by
    have hn : (Fintype.card B:ℝ) ≠ 0 := by positivity
    ext i j
    simp [L,R,Matrix.mul_apply,Fintype.sum_prod_type]
    field_simp
  rw [←hl,←Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,hr]

theorem tensor_left134 [Nonempty B] (S : Matrix B B ℝ) (a : ℝ) :
    (1 - a • (uniform134 B ⊗ₖ S)).det = (1 - a • S).det := by
  have he : 1 - a • (uniform134 B ⊗ₖ S) =
      (1 - a • (S ⊗ₖ uniform134 B)).submatrix (Equiv.prodComm B B) (Equiv.prodComm B B) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.sub_apply,
      Matrix.smul_apply,kronecker_apply,Matrix.one_apply,Prod.mk.injEq,smul_eq_mul]
    simp only [and_comm,mul_comm (uniform134 B i j)]
  rw [he,det_submatrix_equiv_self,tensor_right134]

theorem tensor_uniform134 [Nonempty B] (S : Matrix B B ℝ) (a : ℝ)
    (hs : S * uniform134 B = 0) (hp : uniform134 B * S = 0) :
    (1 - a • (((S+uniform134 B) ⊗ₖ (S+uniform134 B)) -
      uniform134 B ⊗ₖ uniform134 B)).det =
      (1 - a • (S ⊗ₖ S)).det * (1 - a • S).det^2 := by
  rw [tensor134 S _ a hs hp,tensor_left134,tensor_right134,mul_assoc,sq]

theorem tensor_centered134 [Nonempty B] (T : Matrix B B ℝ) (a : ℝ)
    (hr : T * uniform134 B = uniform134 B) (hl : uniform134 B * T = uniform134 B) :
    (1 - a • (T ⊗ₖ T - uniform134 (B × B))).det =
      (1 - a • ((T - uniform134 B) ⊗ₖ (T - uniform134 B))).det *
      (1 - a • (T - uniform134 B)).det^2 := by
  have he : uniform134 B ⊗ₖ uniform134 B = uniform134 (B × B) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [uniform134,Fintype.card_prod]
  have h := tensor_uniform134 (T - uniform134 B) a
    (by rw [Matrix.sub_mul,hr,uniform_sq134,sub_self])
    (by rw [Matrix.mul_sub,hl,uniform_sq134,sub_self])
  rwa [sub_add_cancel,he] at h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tensor_centered134
#print axioms PaperB.Overlap107.tensor134
#print axioms PaperB.Overlap107.tensor_right134
#print axioms PaperB.Overlap107.tensor_left134
#print axioms PaperB.Overlap107.tensor_uniform134
