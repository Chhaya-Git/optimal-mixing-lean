module
public import Center134
public import Doubly134
public import Tensor134
public import Product134

@[expose] public section

/-! Separate the interaction term in the determinant on the actual label set. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Kronecker
open Matrix

theorem joint_center134 {B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (T : Matrix B B ℝ) (a : ℝ)
    (hr : T * uniform134 B = uniform134 B) (hl : uniform134 B * T = uniform134 B) :
    (1 - a • (T ⊗ₖ T - uniform134 B ⊗ₖ uniform134 B)).det =
      (1 - a • ((T - uniform134 B) ⊗ₖ (T - uniform134 B))).det *
      (1 - a • (T - uniform134 B)).det^2 := by
  have h := tensor_uniform134 (T - uniform134 B) a
    (by rw [Matrix.sub_mul,hr,uniform_sq134,sub_self])
    (by rw [Matrix.mul_sub,hl,uniform_sq134,sub_self])
  rwa [sub_add_cancel] at h

theorem combine134 (q : ℕ) [Nonempty (oriented134 (@oneN117 q))] (a θ : ℝ) :
    let S := transfer134 (@oneN117 q) (jump116 θ) - uniform134 (oriented134 (@oneN117 q))
    (1 - a • (transfer134 (@twoN117 q) (pairJump117 θ) - uniform134 (oriented134 (@twoN117 q)))).det =
      (1 - a • (S ⊗ₖ S)).det * (1 - a • S).det^2 :=
  (product134 q θ a).trans (joint_center134 _ a (right134 q θ) (left134 q θ))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.joint_center134
#print axioms PaperB.Overlap107.combine134
