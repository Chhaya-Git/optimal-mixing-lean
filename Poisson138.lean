module
public import Root136
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! Moments and absolute deviation of one Poisson likelihood ratio.
The count is an arbitrary measurable function with the specified atom masses. -/
noncomputable section
namespace PaperB.Overlap107
open Real MeasureTheory
set_option maxHeartbeats 1400000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ} {a t : ℝ}

theorem poisson_transform138 (hX : Measurable X)
    (hlaw : ∀ n, μ.real {ω | X ω = n} = pois125 a n) (g : ℕ → ℝ)
    {b : ℝ} (hs : HasSum (fun n => pois125 a n * g n) b) :
    Integrable (fun ω => g (X ω)) μ ∧ (∫ ω, g (X ω) ∂μ) = b := by
  have he (n : ℕ) : (μ.map X).real {n} = pois125 a n := by
    rw [map_measureReal_apply hX (measurableSet_singleton _)]
    exact hlaw n
  have hi : Integrable g (μ.map X) := by
    rw [← Measure.sum_smul_dirac (μ.map X)]
    refine integrable_sum_dirac (fun _ => measure_ne_top _ _) ?_
    exact hs.summable.norm.congr fun n => by
      rw [←he, norm_mul, Real.norm_of_nonneg measureReal_nonneg]
      rfl
  refine ⟨hi.comp_measurable hX,?_⟩
  rw [←integral_map hX.aemeasurable hi.aestronglyMeasurable,integral_countable hi]
  simpa only [he,smul_eq_mul] using hs.tsum_eq

theorem ratio_mean138 (hX : Measurable X)
    (hlaw : ∀ n, μ.real {ω | X ω = n} = pois125 a n) (_ha : 0 ≤ a) (_ht : 0 < 1+t) :
    Integrable (fun ω => ratio125 a t (X ω)) μ ∧
      (∫ ω, ratio125 a t (X ω) ∂μ) = 1 :=
  poisson_transform138 hX hlaw _ (ratio_sum125 a t)

theorem ratio_square138 (hX : Measurable X)
    (hlaw : ∀ n, μ.real {ω | X ω = n} = pois125 a n) (_ha : 0 ≤ a) (_ht : 0 < 1+t) :
    Integrable (fun ω => (ratio125 a t (X ω))^2) μ ∧
      (∫ ω, (ratio125 a t (X ω))^2 ∂μ) = exp (a*t^2) :=
  poisson_transform138 hX hlaw _ (square_sum125 a t)

theorem ratio_dev138 (hX : Measurable X)
    (hlaw : ∀ n, μ.real {ω | X ω = n} = pois125 a n) (ha : 0 ≤ a) (ht : 0 < 1+t) :
    Integrable (fun ω => |ratio125 a t (X ω)-1|) μ ∧
      (∫ ω, |ratio125 a t (X ω)-1| ∂μ) ≤ √(exp (a*t^2)-1) := by
  let Y := fun ω => ratio125 a t (X ω)
  obtain ⟨hi,hm⟩ := ratio_mean138 hX hlaw ha ht
  obtain ⟨hi₂,hm₂⟩ := ratio_square138 hX hlaw ha ht
  have hi₁ : Integrable (fun ω => |Y ω - 1|) μ := (hi.sub (integrable_const 1)).abs
  refine ⟨hi₁,Real.le_sqrt_of_sq_le ?_⟩
  let m := ∫ ω, |Y ω - 1| ∂μ
  have h : (∫ ω, 2*m*|Y ω-1| - m^2 ∂μ) ≤ ∫ ω, Y ω ^ 2 - 2*Y ω + 1 ∂μ := by
    refine integral_mono ((hi₁.const_mul _).sub (integrable_const _))
      ((hi₂.sub (hi.const_mul _)).add (integrable_const _)) (fun ω => ?_)
    dsimp only
    nlinarith only [sq_nonneg (|Y ω-1| - m), sq_abs (Y ω-1)]
  have hy : Integrable (fun ω => Y ω ^ 2 - 2 * Y ω) μ := hi₂.sub (hi.const_mul 2)
  rw [integral_sub (hi₁.const_mul _) (integrable_const _),
    integral_add hy (integrable_const _),
    integral_sub hi₂ (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
  dsimp only [m,Y] at h
  rw [hm,hm₂] at h
  nlinarith only [h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.poisson_transform138
#print axioms PaperB.Overlap107.ratio_mean138
#print axioms PaperB.Overlap107.ratio_square138
#print axioms PaperB.Overlap107.ratio_dev138
