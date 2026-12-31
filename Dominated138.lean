module
public import Root136
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! First remove the finite coordinate box for each fixed prefix, then
pass to the infinite product under a common integrable envelope. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real MeasureTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem continuous138 {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε,hε,fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact (hf _ _).trans_lt hy

theorem box_tendsto138 (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i))
    (k : ℕ) {g : Ω → ℝ} (hg : Measurable g) (hi : Integrable g μ) (e : ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, (if ∀ i : Fin k, X i.val ω < m then g ω else e) ∂μ)
      atTop (nhds (∫ ω, g ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => |g ω|+|e|)
    (fun m => ?_) (hi.abs.add (integrable_const _)) (fun m => ?_) ?_
  · have hm : MeasurableSet {ω | ∀ i : Fin k, X i.val ω < m} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt (hX i.val) measurable_const
    exact (Measurable.ite hm hg measurable_const).aestronglyMeasurable
  · refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    split
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
    have H : ∀ᶠ m : ℕ in atTop, ∀ i : Fin k, X i.val ω < m :=
      eventually_all.mpr fun i => eventually_gt_atTop _
    filter_upwards [H] with m hm
    exact (ite_eq_left hm).symm

theorem dominated138 {P : ℕ → Ω → ℝ} {Y B : Ω → ℝ}
    (hM : ∀ k, Measurable (P k)) (hB : Integrable B μ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |P k ω| ≤ B ω)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun k => P k ω) atTop (nhds (Y ω)))
    (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i))
    (c : ℝ) (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    |(∫ ω, (if ∀ i : Fin k, X i.val ω < m then f (c * P k ω) else f 0) ∂μ)
      - ∫ ω, f (c * Y ω) ∂μ| < η := by
  let g := fun k ω => f (c * P k ω)
  have hm (k) : Measurable (g k) :=
    (continuous138 hf).measurable.comp (measurable_const.mul (hM k))
  have hi : Integrable (fun ω => |c| * B ω + |f 0|) μ :=
    (hB.const_mul _).add (integrable_const _)
  have hb (k) : ∀ᵐ ω ∂μ, ‖g k ω‖ ≤ |c| * B ω + |f 0| := by
    filter_upwards [hbound] with ω hw
    rw [Real.norm_eq_abs]
    have h := hf (c * P k ω) 0
    rw [sub_zero,abs_mul] at h
    have hs := abs_add_le (g k ω - f 0) (f 0)
    rw [sub_add_cancel] at hs
    exact hs.trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))) le_rfl)
  have hlim : Tendsto (fun k => ∫ ω, g k ω ∂μ)
      atTop (nhds (∫ ω, f (c * Y ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      (hm k).aestronglyMeasurable) hi hb ?_
    filter_upwards [ht] with ω hw
    exact ((continuous138 hf).tendsto _).comp (tendsto_const_nhds.mul hw)
  intro η hη
  filter_upwards [Metric.tendsto_nhds.mp hlim (η/2) (by positivity)] with k hk
  have hbox := box_tendsto138 X hX k (hm k) (hi.mono' (hm k).aestronglyMeasurable (hb k)) (f 0)
  filter_upwards [Metric.tendsto_nhds.mp hbox (η/2) (by positivity)] with m hkm
  rw [←Real.dist_eq]
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hkm hk).trans_eq (add_halves η))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.continuous138
#print axioms PaperB.Overlap107.box_tendsto138
#print axioms PaperB.Overlap107.dominated138
