module
public import Inner133
public import Outer133

@[expose] public section

/-! A pointwise comparison on the inner ball, the intermediate shell and the exterior. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter

theorem Model120.sample_bound133 (H : Model120 N F D M μ) {η t L : ℝ} (hη : 0 < η)
    (ht : 0 ≤ t) (hL : level133 N d M t ≤ L) :
    ∃ n₀ : ℕ, ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V →
      |localMean118 V J N M μ - PaperB.Overlap107.sample133 V N M μ (test133 L)| ≤
        (exp η - 1) * localMean118 V J N M μ +
          (localMean118 V J N M μ - ball121 V J N M (fluct121 (Fintype.card V) t) μ) := by
  obtain ⟨n₁,h₁⟩ := H.uniform132 hη
  obtain ⟨n₂,h₂⟩ := H.outer133 L
  obtain ⟨n₃,h₃⟩ := eventually_atTop.mp (eventual121 H t)
  refine ⟨max (max n₁ n₂) n₃,?_⟩
  intro V J _ _ _ e hV
  simp only [max_le_iff] at hV
  have hw := (h₃ _ hV.2).2
  unfold localMean118 PaperB.Overlap107.sample133 ball121
  rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  by_cases hr : returns118 N f
  · simp only [hr,true_and,ite_true]
    rcases ((iid_law118 H.law).nn f).eq_or_lt with hzero|hpos
    · simp [←hzero]
    have hv : ∀ v i, (f v).2 i ∈ N (f v).1 := by
      intro v
      apply H.legal
      exact (H.law.nn _).lt_of_ne fun hh => hpos.ne' (prod_eq_zero (mem_univ v) hh.symm)
    have hrev := (rev_iff118 H.dp H.symm H.loop f hv).mpr hr
    rw [H.term133 f hrev L,mul_left_comm (iid118 μ f) (cut133 _ _)]
    by_cases hc : close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V))
    · rw [ite_eq_left hc]
      have hx := mul_pos (pow_pos H.mp (Fintype.card J)) (weight_pos120 J N f)
      have hl := log_compare132 hx (h₁ V J e hV.1.1 f hv hr hc)
      have ha := cut_bounds133 L (energy133 (sym133 N M f))
      refine cut_comp133 ha.1 ha.2 (mul_pos hpos hx).le ?_ ?_
      · rw [←mul_sub,abs_mul,abs_of_pos hpos,mul_left_comm (exp η - 1)]
        exact mul_le_mul_of_nonneg_left hl hpos.le
      split
      · rename_i hb
        rw [H.inner133 f hrev ht hL hb,one_mul]
      exact mul_nonneg ha.1 (mul_pos hpos hx).le
    have hb : ¬close117 N M (centre115 f) (words115 f) (fluct121 (Fintype.card V) t) :=
      fun h => hc fun i j hj => (h i j hj).trans_le hw
    simp [hc,hb,cut_zero133 (h₂ V hV.1.2 f hrev hc)]
  simp [hr]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.sample_bound133
