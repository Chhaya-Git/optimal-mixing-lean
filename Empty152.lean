module
public import Main151
public import Main138

@[expose] public section

/-! All negative-rate palettes are handled on one event, including palettes with too few trials to hit every other colour. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def empty152 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q : ℕ, 2 ≤ q → d < q-1 ∨ Draw84.rate d q < 0 → Y115 q G = 0

theorem zero152 {G : Network (Fin n)} (h : ¬∃ c : Fin n → Fin q, frozen115 G c) :
    Y115 q G = 0 := by
  rw [Y115,Nat.cast_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun c hc => h ⟨c,(mem_filter.mp hc).2⟩

theorem away152 (hd : 0 < d) (hq : 2 ≤ q) (hs : Draw84.rate d q < 0) :
    likely137 d (fun _ G => Y115 q G = 0) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (negative148 hq (Or.inr hs))
  rw [sub_zero] at ht
  have h : likely137 d (fun n G => ¬∃ c : Fin n → Fin q, frozen115 G c) := by
    refine ht.congr' ?_
    filter_upwards [graphs_exist138 hd] with n hn
    exact (complement135 d _ hn).symm
  exact h.mono (Eventually.of_forall fun _ _ hG => zero152 hG)

theorem attach152 {P : ∀ n, Network (Fin n) → Prop} (hd : 0 < d) (h : likely137 d P) :
    likely137 d (fun n G => P n G ∧ empty152 d n G) := by
  let S := (range (d+2)).filter fun q => 2 ≤ q ∧ Draw84.rate d q < 0
  apply (h.all S (fun q _ G => Y115 q G = 0) (fun _ hu =>
    away152 hd (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)).regular
  intro n hn G hr hG
  refine ⟨hG.1,fun q hq hs => ?_⟩
  by_cases hi : d < q-1
  · have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact zero152 (no_frozen115 hi hr)
  exact hG.2 q (mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hs.resolve_left hi⟩)

theorem above152 (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    {G : Network (Fin n)} (h : empty152 d n G) (hb : band140 d q) (hu : b ≤ q) :
    Y115 q G = 0 := by
  apply h q hb.1
  right
  apply lt_of_le_of_lt ((rate_anti140 hl e.upper.1.1 hb hu).trans e.upper.1.2)
  exact div_neg_of_neg_of_pos (by norm_num)
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) e.upper.1.1.1))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.zero152
#print axioms PaperB.Overlap107.away152
#print axioms PaperB.Overlap107.attach152
#print axioms PaperB.Overlap107.above152
