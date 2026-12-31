module
public import Main121

@[expose] public section

/-! Each antisymmetric empirical increment has zero mean under the reference word law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.increment (H : Model120 N F D M μ) (b : reps118 N) :
    (∑ p, μ p * (increment118 N p b:ℝ)) = 0 := by
  let g (i j : C) : ℝ := if (i,j) = b.val then 1 else 0
  let u (i j : C) := g i j - g j i
  have hu : (∑ i, rowMass117 N u i) = 0 := by
    simp only [rowMass117,u,sum_sub_distrib,row_reverse117 H.symm g,sub_self]
  have he (p : marked118 C d) :
      score117 d M u p = M * (increment118 N p b:ℝ) := by
    rw [score117,increment118]
    push_cast
    refine congrArg (M * ·) (sum_congr rfl fun i _ => ?_)
    have ht : (p.1,p.2 i) = b.val.swap ↔ (p.2 i,p.1) = b.val := by
      rcases b with ⟨⟨a,c⟩,hb⟩
      simp [and_comm]
    simp [u,g,ht]
  have hm := H.mean u hu
  simp only [he,mul_left_comm (μ _) M,←mul_sum] at hm
  exact (mul_eq_zero.mp hm).resolve_left H.mp.ne'

theorem Model120.angle (H : Model120 N F D M μ) (u : reps118 N → ℝ) :
    (∑ p, μ p * angle119 u p) = 0 := by
  unfold angle119
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (μ _) (u _),←mul_sum,H.increment,mul_zero,sum_const_zero]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.increment
#print axioms PaperB.Overlap107.Model120.angle
