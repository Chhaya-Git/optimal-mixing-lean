module
public import Root136
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-! Testing convergence of real probability laws against functions with Lipschitz constant one. -/
noncomputable section
namespace PaperB.Overlap107
open MeasureTheory Filter

theorem weak138 {l : Filter ℕ} [l.IsCountablyGenerated]
    {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ f : ℝ → ℝ, (∀ x y, |f x - f y| ≤ |x-y|) →
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure ℝ)) l (nhds (∫ x, f x ∂(Q : Measure ℝ)))) :
    Tendsto P l (nhds Q) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f _ ⟨L,hL⟩
  let c := (L:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  have ht := h (fun x => f x / c) (by
    intro x y
    rw [←sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
    have hl := hL.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by unfold c; linarith) (abs_nonneg _)))
  simpa only [integral_div,div_mul_cancel₀ _ hc.ne'] using ht.mul_const c

end PaperB.Overlap107
#print axioms PaperB.Overlap107.weak138
