module
public import Gain117
public import Radius117

@[expose] public section

/-! A compact set of normalized edge deviations. The test and the deviation can be different, which allows one test for many nearby deviations. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C]

def shell120 (N : C → Finset C) : Set (C → C → ℝ) :=
  {x | (∀ i j, |x i j| ≤ 2) ∧ (∀ i j, x i j = x j i) ∧
    (∑ i, rowMass117 N x i) = 0 ∧ 1 ≤ normSq117 N x}

def cost120 (N : C → Finset C) (F : C → C → ℝ) (d M : ℝ) (u x : C → C → ℝ) :=
  (-(d*M*inner117 N u x) + (1+1/(100*d))*(d*M*varForm117 N F d u)/2) +
    d/2*((1+1/(100*d))*M*normSq117 N x/2)

def allowed120 (N : C → Finset C) (u : C → C → ℝ) :=
  (∑ i, rowMass117 N u i) = 0 ∧ ∀ i j, j ∈ N i → |u i j| ≤ 4

theorem cost_cont120 (N : C → Finset C) (F : C → C → ℝ) (d M : ℝ) (u : C → C → ℝ) :
    Continuous (cost120 N F d M u) := by
  unfold cost120 inner117 normSq117
  fun_prop

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cost_cont120
