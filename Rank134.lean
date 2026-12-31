module
public import Mass133
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! The projection onto constant vectors contributes a single factor
of two to the determinant after centering the transition matrix. -/
noncomputable section
namespace PaperB.Overlap107
open Matrix Finset
set_option maxHeartbeats 1500000

def uniform134 (B : Type) [Fintype B] : Matrix B B ℝ :=
  Matrix.of fun _ _ => 1/(Fintype.card B:ℝ)

theorem uniform_sq134 (B : Type) [Fintype B] [Nonempty B] :
    uniform134 B * uniform134 B = uniform134 B := by
  have hn : (Fintype.card B:ℝ) ≠ 0 := by positivity
  ext i j
  simp only [Matrix.mul_apply,uniform134,of_apply,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem uniform_det134 (B : Type) [Fintype B] [Nonempty B] [DecidableEq B] :
    (1 + uniform134 B).det = 2 := by
  let u : Matrix B Unit ℝ := Matrix.of fun _ _ => 1
  let v : Matrix Unit B ℝ := Matrix.of fun _ _ => 1/(Fintype.card B:ℝ)
  have hu : u * v = uniform134 B := by
    ext i j
    simp [Matrix.mul_apply,u,v,uniform134]
  have hn : (Fintype.card B:ℝ) ≠ 0 := by positivity
  rw [←hu,det_one_add_mul_comm,det_unique]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_apply,v,u,of_apply,
    mul_one,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem rank134 {B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (T : Matrix B B ℝ) (d : ℕ) (h : T * uniform134 B = uniform134 B) :
    (1 - ((d:ℝ)-1) • T + (d:ℝ) • uniform134 B).det =
    2 * (1 - ((d:ℝ)-1) • (T - uniform134 B)).det := by
  have he : (1 - ((d:ℝ)-1) • (T - uniform134 B)) * (1 + uniform134 B) =
      1 - ((d:ℝ)-1) • T + (d:ℝ) • uniform134 B := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
      Matrix.sub_mul,h,uniform_sq134,sub_self,smul_zero,sub_zero,smul_sub,
      sub_smul (d:ℝ) 1 (uniform134 B),one_smul]
    abel
  rw [←he,det_mul,uniform_det134,mul_comm]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_sq134
#print axioms PaperB.Overlap107.uniform_det134
#print axioms PaperB.Overlap107.rank134
