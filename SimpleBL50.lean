module
public import MoveBL50

@[expose] public section

/-! A safe transposition keeps the inspected pairs simple and makes the new pair valid. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50
namespace SimpleBL50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open EdgeBL50 MoveBL50

lemma before (h : Safe w i t) (hs : Simple w S) (hi : i ∉ S) :
    Simple (move w i t) S := by
  have hx (j) (hj : j ∈ S) : j ≠ i := fun e => hi (e ▸ hj)
  constructor
  · intro j hj
    apply GraphY50.mem.mp
    change link (move w i t) j ∈ GraphY50.all V
    by_cases ht : j=t.1
    · rw [ht,second h]; exact GraphY50.mem.mpr (MoveBL50.ne h.2)
    rw [old (hx j hj) ht]
    exact GraphY50.mem.mpr (hs.1 _ hj)
  intro j hj k hk he
  by_cases ht : j=t.1
  · by_cases hu : k=t.1
    · exact ht.trans hu.symm
    rw [ht,second h,old (hx k hk) hu] at he
    exact False.elim (fresh h.2 k he)
  by_cases hu : k=t.1
  · rw [hu,second h,old (hx j hj) ht] at he
    exact False.elim (fresh h.2 j he.symm)
  rw [old (hx j hj) ht,old (hx k hk) hu] at he
  exact hs.2 hj hk he

lemma after (h : Safe w i t) (hs : Simple w S) (hi : i ∉ S) :
    Simple (move w i t) (insert i S) := by
  have hb := before h hs hi
  have ht (j) (hj : j ∈ S) : link (move w i t) i ≠ link (move w i t) j := by
    by_cases he : j=t.1
    · rw [he] at hj ⊢
      exact separate h hs hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    rw [first h,old hn he]
    exact fresh h.1 _
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · apply GraphY50.mem.mp
      change link (move w j t) j ∈ GraphY50.all V
      rw [first h]
      exact GraphY50.mem.mpr (MoveBL50.ne h.1)
    exact hb.1 j hj
  intro j hj' k hk' he
  rcases mem_insert.mp hj' with rfl|hj
  · rcases mem_insert.mp hk' with rfl|hk
    · rfl
    exact False.elim (ht k hk he)
  rcases mem_insert.mp hk' with rfl|hk
  · exact False.elim (ht j hj he.symm)
  exact hb.2 hj hk he

end SimpleBL50
#print axioms SimpleBL50.after
