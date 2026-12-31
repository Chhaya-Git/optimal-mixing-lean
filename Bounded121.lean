module
public import Window121
public import Central121
public import Main118

@[expose] public section

/-! Uniform bounds for the central return sums, with a logarithmic window. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

open Filter

def bounded121 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ,
    ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V → localMean118 V J N M μ ≤ K

theorem Model120.bounded (H : Model120 N F D M μ) : bounded121 N M μ := by
  obtain ⟨A,hA,ha⟩ := H.central
  obtain ⟨K,hK,hb⟩ := H.window
  obtain ⟨n₀,hn⟩ := hb 1 le_rfl
  obtain ⟨n₁,h₁⟩ := eventually_atTop.mp (eventual121 H 1)
  refine ⟨A + K * exp (-((1:ℝ)^2*(M/20))), by positivity, max n₀ n₁, ?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hl,hu⟩ := h₁ _ (le_trans (le_max_right _ _) hV)
  have hi := (hn V J e (le_trans (le_max_left _ _) hV)).2
  have h0 := window_nn117 (Fintype.card V)
  have hr : fluct121 (Fintype.card V) 1 ≤ radius117 d M := by linarith only [hl,hu,h0]
  have hs := ha V J e _ hr (by rw [fluct_sq121 Fintype.card_pos,one_pow])
  exact hi.trans (add_le_add hs le_rfl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.bounded
