module
public import Atoms134
public import Vector134
public import Levy134

@[expose] public section

/-! Normalize the exact signed-return measure and identify its integrals without losing the prefactor. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open MeasureTheory Filter

abbrev space134 (N : C → Finset C) := EuclideanSpace ℝ (reps118 N)

def weights134 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ)
    (f : V → marked118 C d) :=
  if returns118 N f then factor133 N d (Fintype.card V) M * iid118 μ f else 0

def law134 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) : ProbabilityMeasure (space134 N) :=
  atoms134 (weights134 (V:=V) N M μ) (fun f => vector134 (sym133 N M f))

theorem weights_nn134 (hm : Law μ) (f : V → marked118 C d) : 0 ≤ weights134 N M μ f :=
  ite_nonneg (mul_nonneg (exp_pos _).le ((iid_law118 hm).nn f)) le_rfl

theorem weights_total134 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) :
    (∑ f : V → marked118 C d, weights134 N M μ f) =
      factor133 N d (Fintype.card V) M * returnMass119 V N μ := by
  unfold weights134 returnMass119
  simp only [mul_sum,mul_ite,mul_zero]

theorem weights_test134 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) (g : (reps118 N → ℝ) → ℝ) :
    (∑ f : V → marked118 C d, weights134 N M μ f * g (sym133 N M f)) =
      sample133 V N M μ g := by
  unfold weights134 sample133
  refine sum_congr rfl fun f _ => ?_
  split <;> ring

theorem weights_char134 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) :
    (∑ f : V → marked118 C d, (weights134 N M μ f:ℂ) *
       Complex.exp (Complex.I * ↑(∑ b, t b * sym133 N M f b))) =
      (factor133 N d (Fintype.card V) M:ℂ) * transform133 V N M μ t := by
  unfold weights134 transform133
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  split <;> simp only [Complex.ofReal_mul,Complex.ofReal_zero,mul_assoc,zero_mul,mul_zero]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.weights_nn134
#print axioms PaperB.Overlap107.weights_total134
#print axioms PaperB.Overlap107.weights_test134
#print axioms PaperB.Overlap107.weights_char134
