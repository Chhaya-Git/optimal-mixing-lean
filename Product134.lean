module
public import Links134
public import Rank134
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! Reindexing the two-colouring links splits both the transition
and the projection onto constants into Kronecker products. -/
noncomputable section
open scoped Classical Kronecker
namespace PaperB.Overlap107
open Matrix
set_option maxHeartbeats 1600000

theorem product134 (q : ℕ) (θ a : ℝ) :
    (1 - a • (transfer134 (@twoN117 q) (pairJump117 θ) -
      uniform134 (oriented134 (@twoN117 q)))).det =
    (1 - a • ((transfer134 (@oneN117 q) (jump116 θ) ⊗ₖ
      transfer134 (@oneN117 q) (jump116 θ)) -
      uniform134 (oriented134 (@oneN117 q)) ⊗ₖ
      uniform134 (oriented134 (@oneN117 q)))).det := by
  rw [←det_submatrix_equiv_self (link_equiv134 q)]
  congr 1
  ext i j
  simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Equiv.apply_eq_iff_eq,kroneckerMap_apply,pair_link134,uniform134,Matrix.of_apply,
    Fintype.card_congr (link_equiv134 q),Fintype.card_prod,Nat.cast_mul]
  rw [div_mul_div_comm,one_mul]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.product134
