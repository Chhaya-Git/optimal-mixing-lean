module
public import SmallP50

@[expose] public section

/-! Tail bound for an individual pair of small sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace TailP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

open SmallP50 PenaltyP50

theorem bound (H : Data (Fintype.card V) d ℓ)
    (h : 64*(A.card + (B.card:ℝ)) ≤ Fintype.card V) :
    uniform d (low A B d ℓ) ≤ exp (-20*ℓ*(A.card+(B.card:ℝ))) := by
  have hs := support A B
  have ht := PartitionZ50.complete hs (Nat.cast_pos.mp H.hn) (Nat.cast_pos.mp H.hd)
  refine le_trans (PartitionZ50.transfer (u:=(3/4*((d:ℝ)/Fintype.card V)*A.card*B.card -
    1024*ℓ*(A.card+(B.card:ℝ)))/32) _ (ExchangeZ50.nonneg hs) ?_ ht)
    (exp_le_exp.mpr (arithmetic (by positivity) ((div_le_one H.hn).mpr H.order)
      (by positivity) (by positivity) H.hl (PenaltyP50.sum A B) ?_ (rate H ?_)))
  · intro D hD hlow
    rw [value (SliceY50.mem.mp hD).1]
    apply exp_le_exp.mpr
    unfold low at hlow
    linarith
  · exact sum_nonneg fun e _ => sub_nonneg.mpr (hs.1 e).2
  have he : ((A ∪ B).card:ℝ) ≤ A.card+(B.card:ℝ) := by exact_mod_cast card_union_le A B
  linarith

end TailP50
#print axioms TailP50.bound
