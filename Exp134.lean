module
public import Density134
public import Full134

@[expose] public section

/-! Express the exponential moment of the centred normal as a Lebesgue integral.
Only the covariance square root is used, so it need not be invertible. -/
noncomputable section
open scoped Classical RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
namespace PaperB.Overlap107
open MeasureTheory ProbabilityTheory Matrix Real Finset
set_option maxHeartbeats 1700000
variable {B : Type} [Fintype B] [DecidableEq B] {G : Matrix B B ℝ}

theorem sqrt_energy134 (hG : G.PosSemidef) (v : B → ℝ) :
    energy133 (fun b => toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt G) (vector134 v) b) =
      v ⬝ᵥ (G *ᵥ v) / 4 := by
  have he (x : EuclideanSpace ℝ B) : energy133 (fun b => x b) = ⟪x,x⟫ / 4 := by
    simp only [energy133, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      sq, sum_div]
  have hs : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt G)) :=
    (CFC.sqrt_nonneg G).isSelfAdjoint.map _
  rw [he, ← hs.adjoint_eq, ContinuousLinearMap.adjoint_inner_left,
    hs.adjoint_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul, CFC.sqrt_mul_sqrt_self _ hG.nonneg, inner_toEuclideanCLM]
  rfl

theorem exp_mean134 (hG : G.PosSemidef) :
    expMean134 G = (√(2*Real.pi))⁻¹ ^ Fintype.card B *
      ∫ v : B → ℝ, exp (-(v ⬝ᵥ ((1 - (1/2:ℝ) • G) *ᵥ v))/2) := by
  have hg : (normal134 G : Measure (EuclideanSpace ℝ B)) = multivariateGaussian 0 G := by
    apply Measure.ext_of_charFun
    ext t
    change charFun _ (vector134 (fun b => t b)) = _
    rw [normal_char134 hG, charFun_multivariateGaussian hG]
    simp [neg_div]
  rw [expMean134, hg, multivariateGaussian, integral_map (by fun_prop)
    (by unfold energy133; fun_prop), density_integral134 _ (by unfold energy133; fun_prop)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  dsimp only
  simp only [zero_add, sqrt_energy134 hG, ← exp_add, sub_mulVec, one_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [show v ⬝ᵥ v = ∑ b, (v b)^2 by simp only [dotProduct, sq]]
  congr 1
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sqrt_energy134
#print axioms PaperB.Overlap107.exp_mean134
