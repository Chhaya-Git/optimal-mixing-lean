module
public import Cov134
public import Scale134

@[expose] public section

/-! A linear transformation acts on a second-moment matrix by
conjugation. In the signed and symmetric basis this identifies all
four covariance blocks, including their distinct normalizations. -/
noncomputable section
namespace PaperB.Overlap107
open Matrix Finset
set_option maxHeartbeats 1800000

theorem cross_conjugate134 {B P : Type} [Fintype B] [Fintype P] (μ : P → ℝ)
    (z : P → B → ℝ) (R : Matrix B B ℝ) :
    R * cross134 μ z z * R.transpose = cross134 μ (fun p => R *ᵥ z p) (fun p => R *ᵥ z p) := by
  ext i j
  change (R i ᵥ* cross134 μ z z) ⬝ᵥ R j = _
  rw [←dotProduct_mulVec,cross_dot134]
  rfl

theorem conjugate134 {B P : Type} [Fintype B] [Fintype P] [DecidableEq B]
    (μ : P → ℝ) (z : P → B ⊕ B → ℝ) (x y : P → B → ℝ) (s : ℝ)
    (h : ∀ p, rotate133 B *ᵥ z p = Sum.elim (fun i => s * x p i) (y p)) :
    rotate133 B * cross134 μ z z * (rotate133 B).transpose =
      Matrix.fromBlocks ((s^2) • cross134 μ x x) (s • cross134 μ x y)
        (s • (cross134 μ x y).transpose) (cross134 μ y y) := by
  rw [cross_conjugate134]
  ext i j
  cases i <;> cases j <;>
    simp only [cross134,Matrix.of_apply,h,Sum.elim_inl,Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul,mul_sum]
  all_goals exact sum_congr rfl fun p _ => by ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cross_conjugate134
#print axioms PaperB.Overlap107.conjugate134
