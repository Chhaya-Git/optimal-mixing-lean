module
public import Gaussian134

@[expose] public section

/-! The standard Gaussian in Euclidean coordinates, with the Lebesgue
normalisation expressed in terms of the number of coordinates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open MeasureTheory ProbabilityTheory Finset Real

theorem density_product134 (B : Type) [Fintype B] :
    Measure.pi (fun _ : B => gaussianReal 0 1) =
      volume.withDensity (fun v : B → ℝ => ENNReal.ofReal (∏ b, gaussianPDFReal 0 1 (v b))) := by
  apply Measure.pi_eq
  intro s _
  have hi : Integrable (fun v : B → ℝ => ∏ b, gaussianPDFReal 0 1 (v b)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ : B => gaussianPDFReal 0 1)
      (fun _ => integrable_gaussianPDFReal 0 1)
  rw [withDensity_apply', ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ fun _ => prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun _ : B => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact prod_congr rfl fun b _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s b)).symm

theorem density134 (B : Type) [Fintype B] :
    stdGaussian (EuclideanSpace ℝ B) =
      (volume.withDensity (fun v : B → ℝ => ENNReal.ofReal
        ((√(2*Real.pi))⁻¹ ^ Fintype.card B * exp (-(∑ b, (v b)^2)/2)))).map vector134 := by
  rw [← map_pi_eq_stdGaussian, density_product134]
  have he (v : B → ℝ) : ∏ b, gaussianPDFReal 0 1 (v b) =
      (√(2*Real.pi))⁻¹ ^ Fintype.card B * exp (-(∑ b, (v b)^2)/2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, prod_mul_distrib,
      prod_const, card_univ, ← Real.exp_sum, ← sum_div, sum_neg_distrib]
  simp_rw [he]
  rfl

theorem density_integral134 {B : Type} [Fintype B]
    (f : EuclideanSpace ℝ B → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂stdGaussian (EuclideanSpace ℝ B)) =
      (√(2*Real.pi))⁻¹ ^ Fintype.card B *
        ∫ v : B → ℝ, exp (-(∑ b, (v b)^2)/2) * f (vector134 v) := by
  have hv : Continuous (@vector134 B _) := PiLp.continuous_toLp 2 _
  rw [density134, integral_map hv.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.density_product134
#print axioms PaperB.Overlap107.density134
#print axioms PaperB.Overlap107.density_integral134
