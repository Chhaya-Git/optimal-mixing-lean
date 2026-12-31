module
public import Mass133
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

/-! Passage from characteristic functions to bounded tests of Euclidean coordinates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset MeasureTheory Filter

def vector134 {B : Type} [Fintype B] (y : B → ℝ) : EuclideanSpace ℝ B := WithLp.toLp 2 y

theorem char_int134 {B : Type} [Fintype B] (ν : Measure (EuclideanSpace ℝ B)) (t : B → ℝ) :
    charFun ν (vector134 t) =
      ∫ z, Complex.exp (Complex.I * ↑(∑ b, t b * z b)) ∂ν := by
  simp only [charFun_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    vector134, mul_comm Complex.I]

theorem test_tendsto134 {B : Type} [Fintype B] {d : ℕ}
    {ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ B)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ B)}
    (h : Tendsto ρ (evenSizes115 d) (nhds ν)) (L : ℝ) :
    Tendsto (fun n => ∫ z, test133 L (fun b => z b) ∂(ρ n : Measure (EuclideanSpace ℝ B)))
      (evenSizes115 d) (nhds (∫ z, test133 L (fun b => z b) ∂(ν : Measure (EuclideanSpace ℝ B)))) := by
  let g : ContinuousMap (EuclideanSpace ℝ B) ℝ :=
    ⟨fun z => test133 L (fun b => z b), (test_continuous133 L).comp
      (PiLp.continuous_ofLp 2 (fun _ : B => ℝ))⟩
  have hb (x y : EuclideanSpace ℝ B) : dist (g x) (g y) ≤ exp (L+1) := by
    rw [Real.dist_eq, abs_le]
    have hx : 0 ≤ g x ∧ g x ≤ exp (L+1) := test_bound133 L _
    have hy : 0 ≤ g y ∧ g y ≤ exp (L+1) := test_bound133 L _
    constructor <;> linarith
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfBound g _ hb)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.char_int134
#print axioms PaperB.Overlap107.test_tendsto134
