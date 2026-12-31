module
public import Envelope138
public import Integral138

@[expose] public section

/-! Absolute convergence of positive independent products, with integrable domination of all partial products. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {R : ℕ → Ω → ℝ}

theorem partial138 (hm : ∀ i, Measurable (R i)) (hi : iIndepFun R μ)
    (hp : ∀ i x, 0 < R i x)
    (hint : ∀ i, Integrable (fun x => |R i x - 1|) μ)
    (hs : Summable (fun i => ∫ x, |R i x - 1| ∂μ)) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ ∀ᵐ x ∂μ, ∀ k : ℕ, |∏ i ∈ range k, R i x| ≤ B x := by
  let D (i : ℕ) (x : Ω) := |R i x - 1|
  have hD : iIndepFun D μ := hi.comp (fun _ y => |y-1|) (fun _ => by fun_prop)
  have hm' : ∀ i, Measurable (D i) := fun i => ((hm i).sub_const 1).abs
  have hn : ∀ i x, 0 ≤ D i x := fun _ _ => abs_nonneg _
  let F (s : Finset ℕ) (x : Ω) := ∏ i ∈ s, D i x
  have h₁ : ∀ s, Integrable (F s) μ := fun s => (prod_integral138 hm' hD hint s).1
  have h₂ : Summable (fun s => ∫ x, F s x ∂μ) := by
    apply (summable_finsetProd_of_summable_nonneg (fun i => integral_nonneg (hn i)) hs).congr
    exact fun s => (prod_integral138 hm' hD hint s).2.symm
  obtain ⟨B,hB,h⟩ := envelope138 (fun s x => prod_nonneg fun i _ => hn i x) h₁ h₂
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with x hx
  intro k
  rw [abs_of_pos (prod_pos fun i _ => hp i x)]
  have ht := hx.2 (range k).powerset
  rw [←prod_one_add] at ht
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => (hp i x).le) ?_) ht
  intro i _
  exact sub_le_iff_le_add'.mp (le_abs_self (R i x-1))

omit [IsProbabilityMeasure μ] in
theorem positive138 (hp : ∀ i x, 0 < R i x)
    (hint : ∀ i, Integrable (fun x => |R i x - 1|) μ)
    (hs : Summable (fun i => ∫ x, |R i x - 1| ∂μ)) :
    ∀ᵐ x ∂μ, HasProd (fun i => R i x) (∏' i, R i x) ∧ 0 < ∏' i, R i x := by
  obtain ⟨_,_,h⟩ := envelope138 (fun _ _ => abs_nonneg _) hint hs
  filter_upwards [h] with x hx
  have h₁ : Summable (fun i => R i x - 1) := summable_abs_iff.mp hx.1
  have h₂ : Summable (fun i => log (R i x)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable h₁
  rw [←Real.rexp_tsum_eq_tprod (fun i => hp i x) h₂]
  exact ⟨Real.hasProd_of_hasSum_log (fun i => hp i x) h₂.hasSum,exp_pos _⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.partial138
#print axioms PaperB.Overlap107.positive138
