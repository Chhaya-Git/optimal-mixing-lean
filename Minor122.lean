module
public import Near122

@[expose] public section

/-! The lower estimate on the entire grid uses parity and the spectral gap away from both peaks. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

open Filter

theorem Model120.minor (H : Model120 N F D M μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n m : ℕ), n₀ ≤ n → 0 < m → Even m → Even (n*d) →
      ∀ a : reps118 N → Fin m,
      let z := series118 N μ (fun i => root119 m (a i));
      -(ε * √(‖z‖^n)) ≤ (z^n).re := by
  obtain ⟨r,hr,hi⟩ := H.near hd he
  obtain ⟨ρ,hρ,h₁,h₂⟩ := far119 H.law hp (half_pos hr)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ h₁).eventually
    (gt_mem_nhds (pow_pos he 2)))
  refine ⟨n₀,?_⟩
  intro n m hn hm hem hen a
  let t := fun i => root119 m (a i)
  have ht (i) : ‖t i‖ = 1 := root_norm119 _
  rcases le_total ‖t-1‖ (r/2) with h₃|h₃
  · exact hi _ _ a h₃
  rcases le_total ‖t+1‖ (r/2) with h₄|h₄
  · obtain ⟨σ,hσ⟩ := half_shift119 hm hem
    have hh : (fun i => root119 m ((σ ∘ a) i)) = -t := funext fun i => hσ _
    have hu : ‖(fun i => root119 m ((σ ∘ a) i)) - (1 : reps118 N → ℂ)‖ ≤ r/2 := by
      rw [hh,show -t-1 = -(t+1) by abel,norm_neg]
      exact h₄
    have h := hi m n (σ ∘ a) hu
    dsimp only at h
    rw [hh,←norm_pow,parity_pow119 H.symm H.loop H.law H.legal ht hen,norm_pow] at h
    exact h
  have hb := h₂ μ H.law (fun p => by linarith only [H.law.nn p]) t ht h₃ h₄
  apply minor122
  exact (sqrt_le_iff.mpr ⟨he.le,(pow_le_pow_left₀ (norm_nonneg _) hb n).trans (h₀ _ hn).le⟩)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.minor
