module
public import Sample133

@[expose] public section

/-! The cutoff can be removed after taking the limit on each fixed test. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter

theorem Model120.approx133 (H : Model120 N F D M μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ n in evenSizes115 d,
      |localMean118 (Fin n) (Fin (n*d/2)) N M μ -
       sample133 (Fin n) N M μ (test133 L)| < ε := by
  obtain ⟨K,hK,n₁,h₁⟩ := H.bounded
  let η := log (1 + ε/2/K)
  have hη : 0 < η := log_pos (lt_add_of_pos_right _ (by positivity))
  obtain ⟨A,_,ha⟩ := H.window
  have hm := H.mp
  have hs : Tendsto (fun t : ℝ => t^2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)
  have ht : Tendsto (fun t : ℝ => A * exp (-(t^2*(M/20)))) atTop (nhds 0) := by
    simpa only [Function.comp_def,mul_zero] using (tendsto_const_nhds (x:=A)).mul
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hs.atTop_mul_const (show 0 < M/20 by positivity))))
  obtain ⟨t,ht',ht''⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨n₂,h₂⟩ := ha t ht'
  filter_upwards [eventually_ge_atTop (level133 N d M t)] with L hL
  obtain ⟨n₃,h₃⟩ := H.sample_bound133 hη (zero_le_one.trans ht') hL
  filter_upwards [even_eventually125 d,evenSizes115.room d,
    (eventually_ge_atTop (max (max n₁ n₂) n₃)).filter_mono (evenSizes115.le d)] with n he hn hN
  have : Nonempty (Fin n) := ⟨⟨0,by have := hn.1; omega⟩⟩
  simp only [max_le_iff] at hN
  have hA := h₁ (Fin n) _ (deal125 he) (by simpa using hN.1.1)
  have hB := (h₂ (Fin n) _ (deal125 he) (by simpa using hN.1.2)).2
  have hC := h₃ (Fin n) _ (deal125 he) (by simpa using hN.2)
  have hD := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (one_le_exp_iff.mpr hη.le))
  rw [show (exp η-1)*K = ε/2 by
    rw [show exp η = 1+ε/2/K from exp_log (by positivity),add_sub_cancel_left,
      div_mul_cancel₀ _ hK.ne']] at hD
  refine lt_of_le_of_lt hC ?_
  linarith only [hB,hD,ht'']

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.approx133
