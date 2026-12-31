module
public import Root136
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! An integrable envelope for all finite partial sums, and almost sure summability. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem envelope138 {I : Type} [Countable I] {F : I → Ω → ℝ}
    (hn : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) μ)
    (hs : Summable (fun i => ∫ x, F i x ∂μ)) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ ∀ᵐ x ∂μ, Summable (fun i => F i x) ∧
      ∀ S : Finset I, ∑ i ∈ S, F i x ≤ B x := by
  let g (i : I) (x : Ω) := ENNReal.ofReal (F i x)
  have hm : ∀ i, AEMeasurable (g i) μ := fun i => (hi i).aemeasurable.ennreal_ofReal
  have hf : (∫⁻ x, ∑' i, g i x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he i : (∫⁻ x, g i x ∂μ) = ENNReal.ofReal (∫ x, F i x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hn i))).symm
    rw [funext he,←ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  have h : AEMeasurable (fun x => ∑' i, g i x) μ := AEMeasurable.tsum hm
  refine ⟨_,integrable_toReal_of_lintegral_ne_top h hf,?_⟩
  filter_upwards [ae_lt_top' h hf] with x hx
  have h₁ := ENNReal.summable_toReal hx.ne
  simp only [g,ENNReal.toReal_ofReal (hn _ _)] at h₁
  refine ⟨h₁,fun S => ?_⟩
  have h₂ := ENNReal.toReal_mono hx.ne
    (ENNReal.sum_le_tsum (f := fun i => g i x) S)
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)] at h₂
  simpa only [g,ENNReal.toReal_ofReal (hn _ _)] using h₂

end PaperB.Overlap107
#print axioms PaperB.Overlap107.envelope138
