module
public import Links134
public import Rank134

@[expose] public section

/-! The directed transition matrices preserve constants on both sides.
These algebraic identities remain valid for arbitrary real jump parameters. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Matrix
set_option maxHeartbeats 1700000
variable {q : ℕ}

theorem sum_edge134 (g : Cell q → ℝ) (h : ∀ i, g (i,i) = 0) :
    (∑ j : oriented134 (@oneN117 q), g (edge134 oneN117 j)) = ∑ a, g a := by
  refine Fintype.sum_of_injective _ (edge_injective134 oneN117) _ _ ?_ (fun _ => rfl)
  rintro ⟨i,j⟩ he
  by_cases hij : j = i
  · subst j; exact h i
  exact (he (edge_range134 one_sym117 (fun k hk => (one_mem117 k k).mp hk rfl)
    ((one_mem117 i j).mpr hij))).elim

theorem row134 (θ : ℝ) (i : oriented134 (@oneN117 q)) :
    ∑ j, transfer134 oneN117 (jump116 θ) i j = 1 := by
  have hi := ((one_mem117 _ _).mp (edge_allowed134 one_sym117 i)).symm
  have hz (k : Fin q) : trans116 q θ (edge134 oneN117 i) (k,k) = 0 :=
    ite_eq_right (fun h => h.2.2 h.2.1)
  simp_rw [one_link134]
  rw [sum_edge134 _ hz]
  exact row_sum116 θ hi

theorem column134 (θ : ℝ) (i : oriented134 (@oneN117 q)) :
    ∑ j, transfer134 oneN117 (jump116 θ) j i = 1 := by
  have hi := ((one_mem117 _ _).mp (edge_allowed134 one_sym117 i)).symm
  simp_rw [one_link134]
  rw [sum_edge134 (fun b => trans116 q θ b (edge134 oneN117 i)) (fun k => diagonal116 _ k _)]
  exact column_sum116 θ hi

theorem right134 (q : ℕ) (θ : ℝ) :
    transfer134 (@oneN117 q) (jump116 θ) * uniform134 _ = uniform134 _ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [uniform134, Matrix.of_apply, ← sum_mul, row134, one_mul]

theorem left134 (q : ℕ) (θ : ℝ) :
    uniform134 _ * transfer134 (@oneN117 q) (jump116 θ) = uniform134 _ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [uniform134, Matrix.of_apply, ← mul_sum, column134, mul_one]

theorem pair_row134 (θ : ℝ) (i : oriented134 (@twoN117 q)) :
    ∑ j, transfer134 twoN117 (pairJump117 θ) i j = 1 := by
  let T := transfer134 (@oneN117 q) (jump116 θ)
  let a := link_equiv134 q i
  refine (Fintype.sum_equiv (link_equiv134 q) _
    (fun b => T a.1 b.1 * T a.2 b.2) (pair_link134 θ i)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [T, ←mul_sum, row134, mul_one]

theorem pair_column134 (θ : ℝ) (j : oriented134 (@twoN117 q)) :
    ∑ i, transfer134 twoN117 (pairJump117 θ) i j = 1 := by
  let T := transfer134 (@oneN117 q) (jump116 θ)
  let b := link_equiv134 q j
  refine (Fintype.sum_equiv (link_equiv134 q) _
    (fun a => T a.1 b.1 * T a.2 b.2) (fun i => pair_link134 θ i j)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [T, ←mul_sum, column134, mul_one]

theorem pair_right134 (q : ℕ) (θ : ℝ) :
    transfer134 (@twoN117 q) (pairJump117 θ) * uniform134 _ = uniform134 _ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [uniform134, Matrix.of_apply, ← sum_mul, pair_row134, one_mul]

theorem pair_left134 (q : ℕ) (θ : ℝ) :
    uniform134 _ * transfer134 (@twoN117 q) (pairJump117 θ) = uniform134 _ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [uniform134, Matrix.of_apply, ← mul_sum, pair_column134, mul_one]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sum_edge134
#print axioms PaperB.Overlap107.row134
#print axioms PaperB.Overlap107.column134
#print axioms PaperB.Overlap107.right134
#print axioms PaperB.Overlap107.left134
#print axioms PaperB.Overlap107.pair_row134
#print axioms PaperB.Overlap107.pair_column134
#print axioms PaperB.Overlap107.pair_right134
#print axioms PaperB.Overlap107.pair_left134
