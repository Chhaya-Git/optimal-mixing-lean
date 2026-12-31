module
public import Taylor122

@[expose] public section

/-! A positive uniform lower bound after extracting the lattice scale. The parity hypothesis is essential. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

def lower122 (N : C → Finset C) (μ : marked118 C d → ℝ) :=
  ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    n₀ ≤ Fintype.card V → Even (Fintype.card V*d) →
    a ≤ √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) * returnMass119 V N μ

def localLower122 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ,
    ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V → a ≤ localMean118 V J N M μ

theorem paired_even122 (e : J × Bool ≃ V × Fin d) : Even (Fintype.card V*d) := by
  have h := half_card120 e
  rw [Fintype.card_prod,Fintype.card_fin] at h
  rw [h,two_mul]
  exact ⟨_,rfl⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.paired_even122
