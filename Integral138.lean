module
public import Root136
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Integrating products of independent functions, including finite sets with no elements. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {R : ℕ → Ω → ℝ}

theorem prod_integral138 (hm : ∀ i, Measurable (R i)) (hi : iIndepFun R μ)
    (hint : ∀ i, Integrable (R i) μ) (S : Finset ℕ) :
    Integrable (fun x => ∏ i ∈ S, R i x) μ ∧
    (∫ x, ∏ i ∈ S, R i x ∂μ) = ∏ i ∈ S, ∫ x, R i x ∂μ := by
  have aux : Integrable (∏ i ∈ S, R i) μ ∧
      (∫ x, (∏ i ∈ S, R i) x ∂μ) = ∏ i ∈ S, ∫ x, R i x ∂μ := by
    induction S using Finset.induction_on with
    | empty => simp; exact integrable_const (1:ℝ)
    | @insert i S h ih =>
      have hd := (hi.indepFun_finsetProd_of_notMem hm h).symm
      rw [prod_insert h,prod_insert h]
      refine ⟨hd.integrable_mul (hint i) ih.1,?_⟩
      rw [hd.integral_mul_eq_mul_integral (hint i).1 ih.1.1,ih.2]
  have he : (fun x => ∏ i ∈ S, R i x) = (∏ i ∈ S, R i) :=
    funext fun x => (Finset.prod_apply x S R).symm
  exact ⟨he.symm ▸ aux.1,by simpa only [Finset.prod_apply] using aux.2⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.prod_integral138
