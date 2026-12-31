module
public import GraphTransfer115

@[expose] public section

/-! Any pairing event that forces simplicity and a graph property is no
more likely than that property under the uniform simple graph law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50
set_option maxHeartbeats 1500000

theorem uniform124 {V : Type} [Fintype V] {d m : ℕ} (hd : 0 < d)
    (h : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V)
    (e : Deals V d m) (P : Network V → Prop) (R : Equiv.Perm (V × Fin d) → Prop)
    (hr : ∀ σ, R σ → EdgeBL50.Simple (source (e.trans σ)) univ ∧
      P (GraphBM50.network (source (e.trans σ)))) :
    (∑ σ, if R σ then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (V × Fin d)) ≤
      EnsembleY50.uniform d P := by
  let Q := fun w : Slots m → V => EdgeBL50.Simple w univ ∧ P (GraphBM50.network w)
  have he (T : (Slots m → V) → Prop) (hT : ∀ w, T w ↔ Q w) :
      (PrefixBL50.words V d m).filter T =
      (ChoiceBM50.clean V d m).filter (fun w => P (GraphBM50.network w)) := by
    ext w
    simp only [hT,Q,ChoiceBM50.clean,PrefixBL50.tested,mem_filter,and_assoc]
  refine le_trans (b := prob (fun g : Deals V d m => Q (source g))) ?_ ?_
  · rw [prob,←Fintype.card_congr (permDeals115 e),←sum_boole,←Equiv.sum_comp (permDeals115 e)]
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
    split
    · rename_i hσ
      split
      · exact le_rfl
      rename_i hbad
      exact (hbad (hr σ hσ)).elim
    split <;> norm_num
  rw [ChoiceBM50.projection h Q,he Q (fun _ => Iff.rfl),ChoiceBM50.uniform h P]
  have hc : 0 < ((ChoiceBM50.clean V d m).card:ℝ) :=
    (mul_pos (SimpleBM50.positive h) (exp_pos _)).trans_le (RateBL50.bound V hd h hn)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc
  exact Nat.cast_le.mpr (card_filter_le _ _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform124
