module
public import Fixed123

@[expose] public section

/-! Shrink the fixed-radius lower bound to the logarithmic window by the weighted annulus estimate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

open Filter

theorem window_tail123 (hM : 0 < M) (K : ℝ) :
    Tendsto (fun n => K * decay120 n M (window117 n)) atTop (nhds 0) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => (log (n:ℝ))^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl
  have hh := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (hs.atTop_mul_const (show 0 < M/20 by positivity)))
  simpa only [decay120,window_square117,Function.comp_def,mul_zero] using
    (tendsto_const_nhds (x:=K)).mul hh

theorem Model120.local_lower (H : Model120 N F D M μ) (h : lower122 N μ) :
    localLower122 N M μ := by
  have hM := H.mp
  have hp := radius_pos117 H.degree hM
  let R := min (radius117 d M/2) (1/(2*M))
  have hR : 0 < R := by unfold R; positivity
  have hr : 2*R ≤ radius117 d M := by
    linarith only [show R ≤ radius117 d M/2 from min_le_left _ _]
  obtain ⟨a,ha,n₀,h₀⟩ := H.fixed_lower h hR (min_le_right _ _)
  obtain ⟨K,_,hb⟩ := H.truncate
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  obtain ⟨n₁,h₁⟩ := eventually_atTop.mp (hl.and
    ((window_tail123 hM K).eventually (gt_mem_nhds (half_pos ha))))
  refine ⟨a/2,half_pos ha,max n₀ n₁,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hs,ht⟩ := h₁ _ ((max_le_iff.mp hV).2)
  have hx : 1 ≤ log (Fintype.card V:ℝ) := hs
  have hu : 0 < window117 (Fintype.card V) :=
    div_pos (zero_lt_one.trans_le hx) (by positivity)
  have hh := hb V J e _ _ hr hu (by rw [window_square117]; exact one_le_pow₀ hx)
  change a/2 ≤ ball121 V J N M (window117 (Fintype.card V)) μ
  linarith only [h₀ V J e (max_le_iff.mp hV).1,hh,ht]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.window_tail123
#print axioms PaperB.Overlap107.Model120.local_lower
