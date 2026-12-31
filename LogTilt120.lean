module
public import Model120

@[expose] public section

/-! Logarithmic moment generating function for the scaled linear tests. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

namespace Model120
variable (H : Model120 N F D M μ)
include H

theorem partition (hu : allowed120 N u) (hR : 0 ≤ R) (hr : 2*R ≤ radius117 d M) :
    log (partition119 μ (Y120 d M R u)) ≤
      R^2*((1+1/(100*(d:ℝ)))*((d:ℝ)*M*varForm117 N F d u)/2) := by
  have hz : (∑ p, μ p * Y120 d M R u p) = 0 := by
    simp only [Y120,mul_left_comm (μ _) R,←mul_sum,H.mean _ hu.1,mul_zero]
  refine (log_partition120 H.law _ hz H.eta.1 H.eta.2 (H.small hu hR hr)).trans_eq ?_
  simp only [Y120,mul_pow,mul_left_comm (μ _) (R^2),←mul_sum,H.second]
  ring

theorem retained (hu : allowed120 N u) (hR : 0 ≤ R) (hr : 2*R ≤ radius117 d M) :
    ∀ p, μ p ≤ 2*tilt119 μ (Y120 d M R u) p :=
  tilted_half120 H.law _ H.eta.1 H.eta.2 (H.small hu hR hr)
end Model120

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.partition
#print axioms PaperB.Overlap107.Model120.retained
