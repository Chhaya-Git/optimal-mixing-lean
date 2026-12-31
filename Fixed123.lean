module
public import Floor122
public import Outside123
public import Compare123

@[expose] public section

/-! A return lower bound survives restriction to any fixed positive edge radius.
The lower constant is independent of that radius. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

variable {C : Type} [Fintype C] {N : C → Finset C} {F : C → C → ℝ}
  {d : ℕ} {M D : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.fixed_uniform123 (H : Model120 N F D M μ) (h : lower122 N μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, 0 < R → R ≤ 1/(2*M) → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
        (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V → a ≤ ball121 V J N M R μ := by
  obtain ⟨b,hb,n₁,h₁⟩ := h
  obtain ⟨c,hc,hcomp⟩ := H.compare
  refine ⟨c*(b/2),by positivity,?_⟩
  intro R hR hr
  obtain ⟨K,ρ,hK,hρ,hrho,ht⟩ := H.outside hR
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp
    ((away_decay119 (Fintype.card (reps118 N)) hρ.le hrho).eventually
      (gt_mem_nhds (show 0 < b/2/K by positivity)))
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hlo := h₁ V hn₁ (paired_even122 e)
  have hh : √(Fintype.card V:ℝ)^Fintype.card (reps118 N) * ρ^Fintype.card V < b/2/K :=
    h₂ _ hn₂
  have hsmall := (lt_div_iff₀ hK).mp hh
  have herr := mul_le_mul_of_nonneg_left (ht V)
    (show 0 ≤ √(Fintype.card V:ℝ)^Fintype.card (reps118 N) by positivity)
  refine le_trans ?_ (hcomp V J e R hr)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [mul_sub]
  linarith only [hlo,hsmall,herr]

theorem Model120.fixed_lower (H : Model120 N F D M μ) (h : lower122 N μ)
    {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/(2*M)) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V → a ≤ ball121 V J N M R μ := by
  obtain ⟨a,ha,hc⟩ := H.fixed_uniform123 h
  exact ⟨a,ha,hc R hR hr⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.fixed_uniform123
#print axioms PaperB.Overlap107.Model120.fixed_lower
