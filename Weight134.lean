module
public import Vector134

@[expose] public section

/-! The continuous cutoffs equal the full weight eventually at each point.
Fatou's lemma transfers a uniform bound to that weight. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real MeasureTheory Filter
variable {B : Type} [Fintype B]

theorem test_point134 (y : B → ℝ) :
    Tendsto (fun L : ℝ => test133 L y) atTop (nhds (exp (energy133 y))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (energy133 y)] with L hL
  rw [test133, cut_one133 hL, mul_one]

theorem test_integrable134 (ν : ProbabilityMeasure (EuclideanSpace ℝ B)) (L : ℝ) :
    Integrable (fun z => test133 L (fun b => z b)) (ν : Measure (EuclideanSpace ℝ B)) := by
  have hc := (test_continuous133 L).comp (PiLp.continuous_ofLp 2 (fun _ : B => ℝ))
  refine (integrable_const (exp (L+1))).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (test_bound133 _ _).1]
  exact (test_bound133 _ _).2

theorem weight134 (ν : ProbabilityMeasure (EuclideanSpace ℝ B)) (K : ℝ)
    (h : ∀ᶠ L : ℝ in atTop,
      (∫ z, test133 L (fun b => z b) ∂(ν : Measure (EuclideanSpace ℝ B))) ≤ K) :
    Integrable (fun z => exp (energy133 (fun b => z b))) (ν : Measure (EuclideanSpace ℝ B)) := by
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (exp_pos _).le)).mpr ?_⟩
  · unfold energy133
    fun_prop
  have ht := lintegral_liminf_le' (u := (atTop : Filter ℝ))
    (fun L => (test_integrable134 ν L).aemeasurable.ennreal_ofReal)
  refine lt_of_le_of_lt (b := ENNReal.ofReal K) ?_ ENNReal.ofReal_lt_top
  refine le_trans (le_trans (lintegral_mono ?_) ht) ?_
  · intro z
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (test_point134 (fun b => z b))).liminf_eq.ge
  · apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [h] with L hL
    rw [← ofReal_integral_eq_lintegral_ofReal (test_integrable134 ν L)
      (ae_of_all _ fun _ => (test_bound133 _ _).1)]
    exact ENNReal.ofReal_le_ofReal hL

theorem weight_tendsto134 (ν : ProbabilityMeasure (EuclideanSpace ℝ B))
    (hi : Integrable (fun z => exp (energy133 (fun b => z b)))
      (ν : Measure (EuclideanSpace ℝ B))) :
    Tendsto (fun L : ℝ => ∫ z, test133 L (fun b => z b) ∂(ν : Measure (EuclideanSpace ℝ B)))
      atTop (nhds (∫ z, exp (energy133 (fun b => z b)) ∂(ν : Measure (EuclideanSpace ℝ B)))) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun L => (test_integrable134 ν L).aestronglyMeasurable)
    (.of_forall fun L => ae_of_all _ fun z => ?_) hi
    (ae_of_all _ fun z => test_point134 (fun b => z b))
  rw [Real.norm_of_nonneg (test_bound133 _ _).1]
  exact mul_le_of_le_one_right (exp_pos _).le (cut_bounds133 _ _).2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.test_point134
#print axioms PaperB.Overlap107.test_integrable134
#print axioms PaperB.Overlap107.weight134
#print axioms PaperB.Overlap107.weight_tendsto134
