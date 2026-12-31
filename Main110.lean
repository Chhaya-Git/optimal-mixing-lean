module
public import Explicit110

@[expose] public section

/-! The statement in the variables of the merged draft. Its only
dependency on the graph limit is the already verified palette_success106
and palette_uniform106. -/
noncomputable section
open scoped Classical
namespace PaperB.Results110
open Real Finset Redraw93
set_option maxHeartbeats 1600000

theorem finite_ii : ∃ d₀ : ℕ, 16 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    1 - 10^113*(d:ℝ)^6/Fintype.card V ≤
      EnsembleY50.uniform d (fun G : Network V => mainSide d G) := by
  obtain ⟨d₀,h₀,hr⟩ := palette_success106
  refine ⟨d₀,h₀,?_⟩
  intro d hd V _ hm hs
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hn : 0 < (Fintype.card V:ℝ) :=
    lt_of_lt_of_le (mul_pos (pow_pos (by linarith only [hd'] : 0 < (d:ℝ)) _) (log_pos hd')) hs
  refine (hr d hd V hm hs).trans ?_
  unfold EnsembleY50.uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro G hG
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨h₁,of_rapid (h₀.trans hd) (Nat.cast_pos.mp hn) h₂⟩

end PaperB.Results110
#print axioms PaperB.Results110.finite_ii

