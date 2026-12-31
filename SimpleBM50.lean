module
public import ChoiceBM50

@[expose] public section

/-! Uniform graph events transfer to pairings with an explicit simplicity factor. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50 PaperB EdgeBL50 PrefixBL50 EnsembleY50
namespace SimpleBM50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {G : Network V} {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open ChoiceBM50 GraphBM50

lemma positive (h : Fintype.card V*d=2*m) : 0 < ((words V d m).card:ℝ) := by
  let e := Fintype.equivOfCardEq (SlotsBF50.size h)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨Prod.fst ∘ e,HistBE50.mem.mpr
    ((HistBE50.perm _ _).trans (ChoiceBM50.law _))⟩)

theorem conditioning (hd : 0 < d) (h : Fintype.card V*d=2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (P : Network V → Prop) :
    exp (-4*(d:ℝ)^2)*EnsembleY50.uniform d P ≤
      prob (fun e : Deals V d m => Simple (source e) univ ∧ P (network (source e))) := by
  let Q := fun w : Slots m → V => Simple w univ ∧ P (network w)
  have he (R : (Slots m → V) → Prop) (hR : ∀ w, R w ↔ Q w) :
      (words V d m).filter R =
      (clean V d m).filter (fun w => P (network w)) := by
    ext w
    simp only [hR,Q,clean,tested,mem_filter,and_assoc]
  have hb : ((words V d m).card:ℝ)*exp (-4*(d:ℝ)^2) ≤ (clean V d m).card :=
    RateBL50.bound V hd h hn
  have hp := positive h
  have hc : 0 < ((clean V d m).card:ℝ) := (mul_pos hp (exp_pos _)).trans_le hb
  rw [ChoiceBM50.uniform h,projection h Q,he Q (fun _ => Iff.rfl),← mul_div_assoc,div_le_div_iff₀ hc hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

end SimpleBM50
#print axioms SimpleBM50.conditioning
