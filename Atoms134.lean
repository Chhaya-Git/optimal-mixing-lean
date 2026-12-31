module
public import Mass133
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-! Finite atomic laws with a fixed fallback at zero when the weights
cannot be normalized. Integrals require no regularity of the test function. -/
noncomputable section
open scoped Classical ENNReal
namespace PaperB.Overlap107
open MeasureTheory Finset
set_option maxHeartbeats 1400000

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [MeasurableSpace E]

def atoms134 (w : A → ℝ) (x : A → E) : ProbabilityMeasure E :=
  if h : (∀ a, 0 ≤ w a) ∧ 0 < ∑ a, w a then
    ⟨∑ a, ENNReal.ofReal (w a / ∑ i, w i) • Measure.dirac (x a),by
      constructor
      simp only [Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (h.1 a) h.2.le),
        ←sum_div,div_self h.2.ne',ENNReal.ofReal_one]⟩
  else ⟨Measure.dirac 0, inferInstance⟩

variable [BorelSpace E] {w : A → ℝ}

private theorem atoms_smul134 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hw : ∀ a, 0 ≤ w a) (hs : 0 < ∑ a, w a) (x : A → E) (f : E → F) :
    (∫ z, f z ∂(atoms134 w x : Measure E)) = ∑ a, (w a / ∑ i, w i) • f (x a) := by
  erw [atoms134,dite_eq_left (And.intro hw hs)]
  change (∫ z, f z ∂(∑ a, ENNReal.ofReal (w a / ∑ i, w i) • Measure.dirac (x a))) = _
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (hw a) hs.le)]
  intro a _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atoms_int134 (hw : ∀ a, 0 ≤ w a) (hs : 0 < ∑ a, w a) (x : A → E) (f : E → ℝ) :
    (∫ z, f z ∂(atoms134 w x : Measure E)) = (∑ a, w a * f (x a)) / (∑ a, w a) := by
  rw [atoms_smul134 hw hs]
  simp only [smul_eq_mul,div_mul_eq_mul_div,sum_div]

theorem atoms_complex134 (hw : ∀ a, 0 ≤ w a) (hs : 0 < ∑ a, w a) (x : A → E) (f : E → ℂ) :
    (∫ z, f z ∂(atoms134 w x : Measure E)) =
      (∑ a, (w a:ℂ) * f (x a)) / ((∑ a, w a:ℝ):ℂ) := by
  rw [atoms_smul134 hw hs]
  simp only [Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div,sum_div]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.atoms134
#print axioms PaperB.Overlap107.atoms_int134
#print axioms PaperB.Overlap107.atoms_complex134
