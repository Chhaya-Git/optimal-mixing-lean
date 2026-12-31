module
public import Vector134
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-! The centred normal law allows singular positive semidefinite covariance. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open MeasureTheory ProbabilityTheory Matrix

def normal134 {B : Type} [Fintype B] (G : Matrix B B ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ B) :=
  ⟨multivariateGaussian 0 G, inferInstance⟩

theorem normal_char134 {B : Type} [Fintype B] {G : Matrix B B ℝ} (hG : G.PosSemidef)
    (t : B → ℝ) :
    charFun (normal134 G : Measure (EuclideanSpace ℝ B)) (vector134 t) =
      Complex.exp (↑(-(t ⬝ᵥ (G *ᵥ t))/2) : ℂ) := by
  change charFun (multivariateGaussian 0 G) (vector134 t) = _
  rw [charFun_multivariateGaussian hG]
  simp [vector134, neg_div]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.normal_char134
