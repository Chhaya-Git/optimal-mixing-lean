module
public import Damping119
public import Period118

@[expose] public section

/-! Linear phase coordinates for the signed count polynomial.
Continuity gives one common neighbourhood for the finite family. -/
noncomputable section
open scoped Classical Topology
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}

def angle119 (u : reps118 N → ℝ) (p : marked118 C d) :=
  ∑ e, u e * (increment118 N p e : ℝ)

theorem angle_eq119 (μ : marked118 C d → ℝ) (u : reps118 N → ℝ) :
    series118 N μ (fun e => Complex.exp (u e * Complex.I)) =
      ∑ p, (μ p:ℂ) * Complex.exp (angle119 u p * Complex.I) := by
  refine sum_congr rfl fun p _ => congrArg (fun z : ℂ => (μ p:ℂ)*z) ?_
  unfold angle119
  rw [Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [←Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem angle_cont119 (N : C → Finset C) (p : marked118 C d) :
    Continuous (fun u : reps118 N → ℝ => angle119 u p) := by
  unfold angle119
  exact continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const

theorem angle_small119 (N : C → Finset C) (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : reps118 N → ℝ, ‖u‖ ≤ r →
      ∀ p : marked118 C d, |angle119 u p| ≤ 1/2 := by
  let U := {u : reps118 N → ℝ | ∀ p : marked118 C d, |angle119 u p| < 1/2}
  have ho : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_lt (angle_cont119 N p).abs continuous_const
  have hz : 0 ∈ U := by
    intro p
    norm_num [angle119]
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine ⟨r/2,half_pos hr,?_⟩
  intro u h p
  have hm : u ∈ U := hu (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h.trans_lt (half_lt_self hr)))
  exact (hm p).le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.angle_eq119
#print axioms PaperB.Overlap107.angle_cont119
#print axioms PaperB.Overlap107.angle_small119
