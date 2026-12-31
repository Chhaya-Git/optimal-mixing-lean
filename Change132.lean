module
public import Compare132

@[expose] public section

/-! The actual and quadratic central expectations differ by a quantity tending to zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

theorem Model120.change132 (H : Model120 N F D M μ) :
    Tendsto (fun n => localMean118 (Fin n) (Fin (n*d/2)) N M μ -
      gaussian132 (Fin n) N M μ) (evenSizes115 d) (nhds 0) := by
  obtain ⟨K,hK,n₁,h₁⟩ := H.bounded
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := log (1 + ε/2/K)
  have hη : 0 < η := log_pos (lt_add_of_pos_right _ (by positivity))
  obtain ⟨n₂,h₂⟩ := H.compare132 hη
  filter_upwards [even_eventually125 d,evenSizes115.room d,
    (eventually_ge_atTop (max n₁ n₂)).filter_mono (evenSizes115.le d)] with n he hn hN
  have : Nonempty (Fin n) := ⟨⟨0,by have := hn.1; omega⟩⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hN
  have hA := h₁ (Fin n) _ (deal125 he) (by simpa using ha)
  have hB := h₂ (Fin n) _ (deal125 he) (by simpa using hb)
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (hB.trans (mul_le_mul_of_nonneg_left hA
    (sub_nonneg.mpr (one_le_exp_iff.mpr hη.le)))) ?_
  rw [show exp η = 1+ε/2/K from exp_log (by positivity),add_sub_cancel_left,
    div_mul_cancel₀ _ hK.ne']
  exact half_lt_self hε

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.change132
