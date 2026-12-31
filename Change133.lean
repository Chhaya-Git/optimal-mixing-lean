module
public import Local133
public import Integrable133
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Rescaling the integral of a Fourier peak and continuity of its integrand. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open MeasureTheory Real Finset

theorem scale_integral133 {B : Type} [Fintype B] (f : (B → ℝ) → ℂ) (r : ℝ) (n : ℕ) :
    (∫ v, (Metric.ball 0 r).indicator f (scale133 n v)) =
      (√(n:ℝ)^Fintype.card B) • (∫ u in Metric.ball 0 r, f u) := by
  unfold scale133
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (Real.sqrt_nonneg _),
    Module.finrank_pi, integral_indicator measurableSet_ball]

theorem continuous_tilt133 {C : Type} [Fintype C] {d : ℕ} (N : C → Finset C)
    (M : ℝ) (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) (n : ℕ) :
    Continuous (fun u => tilt133 N M μ t u n ^ n) := by
  simp_rw [tilt_eq133, angle119]
  fun_prop

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scale_integral133
#print axioms PaperB.Overlap107.continuous_tilt133
