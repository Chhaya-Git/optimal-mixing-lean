module
public import Strict134
public import Cov134
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! The signed block is positive definite, and hence its determinant
is a unit for Schur elimination. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Matrix
set_option maxHeartbeats 1700000

variable {C : Type} [Fintype C] {d : ℕ}

theorem signed_pos134 (N : C → Finset C) {μ : marked118 C d → ℝ} (hm : Law μ)
    (hd : damped119 N μ) :
    (cross134 μ (signed134 N) (signed134 N)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec,Matrix.isHermitian_iff_isSymm]
  refine ⟨cross_symm134 _ _,?_⟩
  intro v hv
  rw [star_trivial,cross_dot134]
  simp only [mul_assoc,←sq]
  exact strict134 N hm hd v hv

theorem signed_unit134 (N : C → Finset C) {μ : marked118 C d → ℝ} (hm : Law μ)
    (hd : damped119 N μ) :
    IsUnit (cross134 μ (signed134 N) (signed134 N)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (signed_pos134 N hm hd).isUnit

end PaperB.Overlap107
#print axioms PaperB.Overlap107.signed_pos134
#print axioms PaperB.Overlap107.signed_unit134
