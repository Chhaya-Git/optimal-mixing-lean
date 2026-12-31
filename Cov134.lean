module
public import Mass133
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-! Exact finite second moments of the signed and symmetric increments.
The formulas do not require normalization or nonsingularity. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Matrix
set_option maxHeartbeats 1500000

variable {B P : Type} [Fintype B] [Fintype P]

def cross134 (μ : P → ℝ) (x y : P → B → ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => ∑ p, μ p * x p i * y p j

omit [Fintype B] in
theorem cross_symm134 (μ : P → ℝ) (x : P → B → ℝ) : (cross134 μ x x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [cross134,Matrix.of_apply]
  exact sum_congr rfl fun p _ => mul_right_comm _ _ _

theorem cross_dot134 (μ : P → ℝ) (x y : P → B → ℝ) (v t : B → ℝ) :
    v ⬝ᵥ (cross134 μ x y *ᵥ t) = ∑ p, μ p * (v ⬝ᵥ x p) * (t ⬝ᵥ y p) := by
  have h (i : B) : (cross134 μ x y *ᵥ t) i = ∑ p, μ p * x p i * (t ⬝ᵥ y p) := by
    simp only [mulVec,dotProduct,cross134,Matrix.of_apply,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
  change (∑ i, v i * (cross134 μ x y *ᵥ t) i) =
    ∑ p, μ p * (∑ i, v i * x p i) * (t ⬝ᵥ y p)
  simp only [h,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => by ring

theorem cross_square134 (μ : P → ℝ) (x y : P → B → ℝ) (v t : B → ℝ) :
    (∑ p, μ p * (v ⬝ᵥ x p + t ⬝ᵥ y p)^2) =
      v ⬝ᵥ (cross134 μ x x *ᵥ v) + 2*(v ⬝ᵥ (cross134 μ x y *ᵥ t)) +
        t ⬝ᵥ (cross134 μ y y *ᵥ t) := by
  rw [cross_dot134,cross_dot134,cross_dot134,mul_sum,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

variable {C : Type} [Fintype C] {d : ℕ}

def signed134 (N : C → Finset C) (p : marked118 C d) (b : reps118 N) : ℝ :=
  increment118 N p b

theorem variance134 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (t v : reps118 N → ℝ) :
    variance133 N M μ t v =
      v ⬝ᵥ (cross134 μ (signed134 N) (signed134 N) *ᵥ v) +
      2*(v ⬝ᵥ (cross134 μ (signed134 N) (symmetricStep133 N M) *ᵥ t)) +
        t ⬝ᵥ (cross134 μ (symmetricStep133 N M) (symmetricStep133 N M) *ᵥ t) :=
  cross_square134 μ (signed134 N) (symmetricStep133 N M) v t

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cross_symm134
#print axioms PaperB.Overlap107.cross_dot134
#print axioms PaperB.Overlap107.cross_square134
#print axioms PaperB.Overlap107.variance134
