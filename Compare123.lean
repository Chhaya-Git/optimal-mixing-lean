module
public import Main121

@[expose] public section

/-! Restrict the Fourier return event to a ball of admissible edge
frequencies, then apply the uniform pairing lower bound there. -/
noncomputable section
open scoped Classical Real
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {C : Type} [Fintype C] {N : C → Finset C} {F : C → C → ℝ}
  {d : ℕ} {M D : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.compare (H : Model120 N F D M μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → ∀ R : ℝ, R ≤ 1/(2*M) →
      K * √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
        (returnMass119 V N μ - ∑ f : V → marked118 C d,
          if ¬close117 N M (centre115 f) (words115 f) R then iid118 μ f else 0) ≤
        ball121 V J N M R μ := by
  obtain ⟨K,hK,hw⟩ := H.lowerWeight
  refine ⟨K,hK,?_⟩
  intro V J _ _ _ e R hR
  rw [returnMass119,←sum_sub_distrib,mul_sum,ball121]
  refine sum_le_sum fun f _ => ?_
  have hp := (iid_law118 H.law).nn f
  by_cases hf : returns118 N f
  · rw [ite_eq_left hf]
    by_cases hc : close117 N M (centre115 f) (words115 f) R
    · rw [ite_eq_right (not_not.mpr hc),sub_zero,ite_eq_left (And.intro hf hc),mul_comm]
      rcases hp.eq_or_lt with hz|hz
      · simp [←hz]
      have hv : ∀ v i, (f v).2 i ∈ N (f v).1 := by
        intro v
        apply H.legal
        exact (H.law.nn _).lt_of_ne fun hh => hz.ne' (prod_eq_zero (mem_univ v) hh.symm)
      exact mul_le_mul_of_nonneg_left (hw V J e f hv
        ((rev_iff118 H.dp H.symm H.loop f hv).mpr hf)
        (fun i j hj => (hc i j hj).trans_le hR)) hp
    simp [hc]
  rw [ite_eq_right hf,ite_eq_right (show ¬(returns118 N f ∧
    close117 N M (centre115 f) (words115 f) R) from fun h => hf h.1)]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (ite_nonneg hp le_rfl))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.compare
