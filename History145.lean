module
public import Deal145

@[expose] public section

/-! The greedy history is fixed under permutations of unexposed stubs.
This statement permits loops and multiple edges in the pairing. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50 EdgeBL50 GraphBM50
set_option maxHeartbeats 1400000
variable {n d m k : ℕ} {v : Fin n}

theorem adjacent145 {V : Type} [Fintype V] (w : Slots m → V) (a b : V) :
    b ∈ (network w).nb a ↔ b ≠ a ∧ ∃ t, w t = a ∧ w (mate t) = b := by
  rw [network,GraphY50.edgeOf]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    rcases key_eq hi with h|h
    · exact ⟨(i,false),h.1,h.2⟩
    exact ⟨(i,true),h.2,h.1⟩
  rintro ⟨t,rfl,rfl⟩
  exact mem_image.mpr ⟨t.1,mem_univ _,(EdgeBL50.ends w t).symm⟩

theorem shift_slot145 (e : Deals (Fin n) d m) (σ : Equiv.Perm (Unseen145 v d))
    (s : Slots m) : Equiv.Perm.ofSubtype σ (shift145 e σ s) = e s :=
  Equiv.apply_symm_apply _ _

theorem prior_slot145 (e : Deals (Fin n) d m) (σ : Equiv.Perm (Unseen145 v d))
    (s : Slots m) {a : Fin n} (ha : a < v) :
    source (shift145 e σ) s = a ↔ source e s = a := by
  have he := shift_slot145 e σ s
  constructor
  · intro h
    have hn : ¬ v ≤ (shift145 e σ s).1 := not_le.mpr (h.trans_lt ha)
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hn] at he
    rw [source,←he]
    exact h
  intro h
  have hn : ¬ v ≤ (e s).1 := not_le.mpr (h.trans_lt ha)
  have hu : shift145 e σ s = e s := (Equiv.Perm.ofSubtype σ).injective
    (he.trans (Equiv.Perm.ofSubtype_apply_of_not_mem σ hn).symm)
  rw [source,hu]
  exact h

theorem past_eq145 (e : Deals (Fin n) d m) (σ : Equiv.Perm (Unseen145 v d))
    (k : ℕ) : ∀ x < v, greedy145 (network (source (shift145 e σ))) k x =
      greedy145 (network (source e)) k x := by
  refine agree145 k fun a b ha hb => ?_
  rw [adjacent145,adjacent145]
  exact and_congr_right fun _ => exists_congr fun t =>
    and_congr (prior_slot145 e σ t ha) (prior_slot145 e σ (mate t) hb)

theorem hit145 (e : Deals (Fin n) d m) (σ : Equiv.Perm (Unseen145 v d))
    (k : ℕ) (h : miss145 k v (shift145 e σ)) :
    ∀ i : Fin k, ∃ j, past145 e k v (σ (row145 v d j)) = some i := by
  intro i
  obtain ⟨u,hu,hl,hg⟩ := (skip145 _ _ _).mp h i
  obtain ⟨_,s,hs,hm⟩ := (adjacent145 _ _ _).mp hu
  let j := (shift145 e σ s).2
  have hj : (row145 v d j).val = shift145 e σ s := Prod.ext hs.symm rfl
  have hw : e.symm (σ (row145 v d j)).val = s := by
    rw [←Equiv.Perm.ofSubtype_apply_coe,hj,shift_slot145,e.symm_apply_apply]
  refine ⟨j,?_⟩
  unfold past145
  rw [hw,(prior_slot145 e σ (mate s) hl).mp hm]
  simpa only [ite_eq_left hl, past_eq145 e σ k u hl] using hg

end PaperB.Overlap107
#print axioms PaperB.Overlap107.adjacent145
#print axioms PaperB.Overlap107.shift_slot145
#print axioms PaperB.Overlap107.prior_slot145
#print axioms PaperB.Overlap107.past_eq145
#print axioms PaperB.Overlap107.hit145
