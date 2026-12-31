module
public import JSGroupTail
public import JSTail

@[expose] public section

/-! Marginal distribution of labels in one class, before assigning the flags. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1350000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}

abbrev Row (f : Fin n → Fin q) (i : Fin q) := {v : Fin n // f v = i}

def rowLaw (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) (i j : Fin q) : ℝ :=
  (HistBE50.freq (codes w) (i,j):ℝ) / (Fintype.card (Row f i)*d)

def rowWord (f : Fin n → Fin q) (i : Fin q) (C : Stub (Fin n) d → Label (Fin q))
    (g : Stub (Fin n) d → Bool) (v : Row f i) (b : Fin d) : Fin q × Bool :=
  ((C (v.val,b)).2,g (v.val,b))

lemma row_card (f : Fin n → Fin q) (i : Fin q) :
    Fintype.card (Row f i) = HistBE50.freq f i := by
  rw [Fintype.card_subtype,HistBE50.freq]
  congr 1
  ext
  simp

lemma row_count (w : Slots m → Fin q) (i j : Fin q) :
    (HistBE50.freq (codes w) (i,j):ℝ) = JSCore.pool w i j := by
  rw [HistBE50.cast,Fintype.sum_prod_type,
    JSCore.pool,JSCore.hits,JSCore.hits,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_bool,add_comm]
  simp [codes,EdgeBL50.mate,and_comm]

lemma row_total (w : Slots m → Fin q) (i : Fin q) :
    ∑ j, HistBE50.freq (codes w) (i,j) = HistBE50.freq w i := by
  simp_rw [HistBE50.sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hz : w z = i
  · simp [codes,hz]
  simp [codes,hz]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.row_card
#print axioms PaperB.Overlap107.Peel.row_count
#print axioms PaperB.Overlap107.Peel.row_total
