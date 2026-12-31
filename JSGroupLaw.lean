module
public import JSGroupRows

@[expose] public section

/-! The fractions in a balanced row are a probability distribution with
the lower bound required by the one-class calculation. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real
set_option maxHeartbeats 1200000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}

lemma row_size (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (hb : JSCore.balanced (JSCore.fraction d q) (JSCore.classes f)) (i : Fin q) :
    (n:ℝ)/(2*q) ≤ Fintype.card (Row f i) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have ht := (abs_le.mp (hb i)).1
  have hh : 1/(2*(q:ℝ)) ≤ JSCore.classes f i := by
    have hu := (JSCore.frac hd hz).2
    field_simp at ht ⊢
    linarith only [ht,hu]
  rw [JSCore.classes,ModeBE50.empirical,Fintype.card_fin,le_div_iff₀ (by positivity)] at hh
  rw [row_card]
  simpa only [one_div,inv_mul_eq_div] using hh

lemma row_pos (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (hb : JSCore.balanced (JSCore.fraction d q) (JSCore.classes f)) (i : Fin q) :
    0 < Fintype.card (Row f i) := by
  have hq : 0 < q := by have := hz.1; omega
  exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) (row_size hd hz hn hb i))

lemma row_law (hd : 0 < d) {i : Fin q} (hi : 0 < Fintype.card (Row f i))
    (hw : HistBE50.freq w = fun i => HistBE50.freq f i * d) :
    Law (rowLaw d f w i) := by
  refine ⟨fun j => by unfold rowLaw; positivity,?_⟩
  unfold rowLaw
  rw [←sum_div,←Nat.cast_sum,row_total,hw,Nat.cast_mul,← row_card,div_self (by positivity)]

lemma row_identity (hd : 0 < d) {i : Fin q} (hi : 0 < Fintype.card (Row f i))
    (w : Slots m → Fin q) (j : Fin q) :
    Fintype.card (Row f i)*(d * rowLaw d f w i j) = JSCore.pool w i j := by
  rw [rowLaw,row_count,←mul_assoc,mul_div_cancel₀ _ (by positivity)]

lemma row_floor (hd : 0 < d) {i : Fin q} (hi : 0 < Fintype.card (Row f i))
    (hz : coreZone150 d q) (hp : JSCore.largePools d f w) :
    JSTail.poolFloor d i (rowLaw d f w i) := by
  intro j hj
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have hl := (div_le_iff₀ hq).mp (hp i j hj.symm)
  rw [←row_identity hd hi w j, ←row_card] at hl
  exact le_of_mul_le_mul_right (by linarith only [hl])
    (show 0 < (Fintype.card (Row f i):ℝ) * d by positivity)

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.row_law
#print axioms PaperB.Overlap107.Peel.row_floor
