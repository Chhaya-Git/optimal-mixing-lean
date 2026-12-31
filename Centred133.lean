module
public import Connect133

@[expose] public section

/-! Both components of the joint phase are centered. Each allowed directed
cell has mean d/M, with no per-position exchangeability assumption. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {M D : ℝ} {F : C → C → ℝ} {μ : marked118 C d → ℝ}

theorem Model120.hist_mean133 (H : Model120 N F D M μ) {a : C × C} (ha : a.2 ∈ N a.1) :
    (∑ p, μ p * (hist115 (fun i => (p.1,p.2 i)) a : ℝ)) = (d:ℝ)/M := by
  have he (p : marked118 C d) : score117 d M (edgeTest123 M a.1 a.2) p =
      M * ((hist115 (fun i => (p.1,p.2 i)) a : ℝ) - (d:ℝ)/M) := by
    rw [score117,hist115,←sum_boole]
    simp only [edgeTest123,Prod.mk.eta,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one_div]
    refine congrArg (fun z : ℝ => M * (z-(d:ℝ)/M)) (sum_congr rfl fun i _ => ?_)
    split <;> rfl
  have hz := H.edge_zero123 ha
  simp only [he,mul_left_comm (μ _) M,←mul_sum] at hz
  have ht := (mul_eq_zero.mp hz).resolve_left H.mp.ne'
  simpa only [mul_sub,sum_sub_distrib,←sum_mul,H.law.total,one_mul,sub_eq_zero] using ht

theorem Model120.symmetric_mean133 (H : Model120 N F D M μ) (b : reps118 N) :
    (∑ p, μ p * symmetricStep133 N M p b) = 0 := by
  have hr : b.val.swap.2 ∈ N b.val.swap.1 := (H.symm _ _).mp b.property.1
  unfold symmetricStep133
  simp only [←mul_div_assoc,←sum_div,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    ←sum_mul,H.law.total,H.hist_mean133 b.property.1,H.hist_mean133 hr]
  ring

theorem Model120.wave_mean133 (H : Model120 N F D M μ) (t : reps118 N → ℝ) :
    (∑ p, μ p * wave133 N M p t) = 0 := by
  unfold wave133
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (μ _) (t _),←mul_sum,H.symmetric_mean133,mul_zero,sum_const_zero]

theorem Model120.phase_mean133 (H : Model120 N F D M μ) (u t : reps118 N → ℝ) :
    (∑ p, μ p * (angle119 u p + wave133 N M p t)) = 0 := by
  simp only [mul_add,sum_add_distrib,H.angle,H.wave_mean133,add_zero]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.hist_mean133
#print axioms PaperB.Overlap107.Model120.symmetric_mean133
#print axioms PaperB.Overlap107.Model120.wave_mean133
#print axioms PaperB.Overlap107.Model120.phase_mean133
