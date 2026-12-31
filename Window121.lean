module
public import Truncate121
public import Window117

@[expose] public section

/-! The error from replacing the window by a fixed number of standard deviations. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

open Filter

def fluct121 (n : ℕ) (t : ℝ) := t / √(n:ℝ)

theorem fluct_sq121 {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n:ℝ)*(fluct121 n t)^2 = t^2 := by
  rw [fluct121,div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem fluct_decay121 {n : ℕ} (hn : 0 < n) (M t : ℝ) :
    decay120 n M (fluct121 n t) = exp (-(t^2*(M/20))) := by
  rw [decay120,fluct_sq121 hn]

theorem eventual121 (H : Model120 N F D M μ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2*window117 n ≤ radius117 d M ∧ fluct121 n t ≤ window117 n := by
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop t)
  have hr := radius_pos117 H.degree H.mp
  filter_upwards [hl,window_tendsto117.eventually (gt_mem_nhds
    (show (0:ℝ) < radius117 d M / 2 by positivity))] with n hn h
  exact ⟨by linarith only [h], div_le_div_of_nonneg_right hn (by positivity)⟩

theorem Model120.window (H : Model120 N F D M μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
        (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V →
        let n := Fintype.card V
        let b := ball121 V J N M (fluct121 n t) μ
        b ≤ localMean118 V J N M μ ∧
        localMean118 V J N M μ ≤ b + K * exp (-(t^2*(M/20))) := by
  obtain ⟨K,hK,hb⟩ := H.truncate
  refine ⟨K,hK,?_⟩
  intro t ht
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (eventual121 H t)
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hl,hu⟩ := hn _ hV
  have hn' := Fintype.card_pos (α:=V)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hr : 0 < fluct121 (Fintype.card V) t := div_pos ht' (by positivity)
  have hs : 1 ≤ (Fintype.card V:ℝ)*(fluct121 (Fintype.card V) t)^2 := by
    rw [fluct_sq121 hn']
    exact one_le_pow₀ ht
  refine ⟨ball_mono121 V J H.law H.mp hu, ?_⟩
  have hi := hb V J e _ _ hl hr hs
  rw [fluct_decay121 hn'] at hi
  exact hi

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fluct_sq121
#print axioms PaperB.Overlap107.fluct_decay121
#print axioms PaperB.Overlap107.eventual121
#print axioms PaperB.Overlap107.Model120.window
