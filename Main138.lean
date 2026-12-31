module
public import Limit138
public import Law138

@[expose] public section

/-! Weak convergence of the normalized number of isolated colourings and the almost sure properties of its cycle product. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d q : ℕ} {ℓ r : ℝ} {X : ℕ → Ω → ℕ}

theorem distribution138 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n) :
    Tendsto (countsLaw138 d q) (evenSizes115 d)
      (nhds (ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω) (limit138 d q X))) ∧
    (∀ᵐ ω ∂μ, HasProd (fun i => cycleFactor138 d q (i+2) (X (i+2) ω))
      (tail138 d q 2 (fun i => X (i+2) ω)) ∧ 0 < limit138 d q X ω) ∧
    (∀ c : ℝ, ¬ ∀ᵐ ω ∂μ, limit138 d q X ω = c) := by
  have H := scale_of_band (band135 hq hl hb).1 hl rfl rfl hb
  refine ⟨counts_weak138 (graphs_exist138 H.params117.2.2.1) ?_,?_,
    H.nonconstant138 hm hi hx (H.tail_pos138 (by decide) hm hx)⟩
  · intro f hf
    change Tendsto _ _ (nhds (∫ x, f x ∂μ.map (limit138 d q X)))
    rw [integral_map (measurable_limit138 d q hm).aemeasurable
      (continuous138 hf).measurable.aestronglyMeasurable]
    exact isolation_test138 hq hl hb hs hm hi hx f hf
  filter_upwards [H.tail_pos138 le_rfl hm hx] with ω hω
  exact ⟨hω.1,mul_pos H.factor_pos138 hω.2⟩

theorem cycles138 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ X : ℕ → Ω → ℕ,
    ∃ hp : IsProbabilityMeasure μ,
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      (∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n) ∧
      Tendsto (countsLaw138 d q) (evenSizes115 d)
        (nhds (ProbabilityMeasure.map (⟨μ,hp⟩ : ProbabilityMeasure Ω) (limit138 d q X))) ∧
      (∀ᵐ ω ∂μ, HasProd (fun i => cycleFactor138 d q (i+2) (X (i+2) ω))
        (tail138 d q 2 (fun i => X (i+2) ω)) ∧ 0 < limit138 d q X ω) ∧
      (∀ c : ℝ, ¬ ∀ᵐ ω ∂μ, limit138 d q X ω = c) := by
  have H := scale_of_band (band135 hq hl hb).1 hl rfl rfl hb
  obtain ⟨Ω,m,μ,X,hp,hm,hi,hx⟩ := space138 (means125 d) (fun i => (H.means_pos138 i).le)
  exact ⟨Ω,m,μ,X,hp,hm,hi,hx,distribution138 hq hl hb hs hm hi hx⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.distribution138
#print axioms PaperB.Overlap107.cycles138
