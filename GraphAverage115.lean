module
public import GraphTransfer115

@[expose] public section

/-! The mean number of accepted assignments is also the sum of their
success probabilities. Any accepted assignment contributes at least
one to the count. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset EnsembleY50
set_option maxHeartbeats 1600000
variable {V A : Type} [Fintype V] [Fintype A]

def graphMean115 (d : ℕ) (P : Network V → (V → A) → Prop) : ℝ :=
  ∑ c : V → A, EnsembleY50.uniform d (fun G => P G c)

theorem uniform_nn115 (d : ℕ) (P : Network V → Prop) :
    0 ≤ EnsembleY50.uniform d P := by
  unfold EnsembleY50.uniform
  positivity

theorem graphMean_nn115 (d : ℕ) (P : Network V → (V → A) → Prop) :
    0 ≤ graphMean115 d P :=
  sum_nonneg fun _ _ => uniform_nn115 d _

theorem graphMean_eq115 (d : ℕ) (P : Network V → (V → A) → Prop) :
    graphMean115 d P =
      (∑ G ∈ ensemble V d, ((univ.filter fun c : V → A => P G c).card:ℝ)) /
        (ensemble V d).card := by
  unfold graphMean115 EnsembleY50.uniform
  simp_rw [←sum_boole]
  rw [←sum_div,sum_comm]

theorem exists_le_mean115 (d : ℕ) (P : Network V → (V → A) → Prop) :
    EnsembleY50.uniform d (fun G => ∃ c, P G c) ≤ graphMean115 d P := by
  rw [graphMean_eq115,EnsembleY50.uniform,←sum_boole]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  split
  · rename_i h
    obtain ⟨c,hc⟩ := h
    exact_mod_cast (card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩ :
      0 < (univ.filter fun c : V → A => P G c).card)
  · exact Nat.cast_nonneg _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_nn115
#print axioms PaperB.Overlap107.graphMean_nn115
#print axioms PaperB.Overlap107.graphMean_eq115
#print axioms PaperB.Overlap107.exists_le_mean115
