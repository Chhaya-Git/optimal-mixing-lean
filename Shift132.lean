module
public import Card132
public import Expand132

@[expose] public section

/-! A relative cell offset is exactly the empirical directed-edge shift
multiplied by the number of allowed directed cells. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]
  {d : ℕ} {N : C → Finset C} {M : ℝ}

theorem offset_shift132 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d) (b : C × C) :
    offset132 (((d:ℝ)/M) * Fintype.card V) (hist115 (ports115 f) b) =
      M * shift117 M (centre115 f) (words115 f) b.1 b.2 := by
  rw [ports_shift120,Prod.mk.eta,offset132,emp115,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul]
  have hV : 0 < (Fintype.card V:ℝ) := by positivity
  field_simp

theorem shift132 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hc : close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V)))
    (b : reps118 N) :
    |offset132 (((d:ℝ)/M) * Fintype.card V) (hist115 (ports115 f) b.val)| ≤
      M * window117 (Fintype.card V) := by
  rw [offset_shift132 hd hM,abs_mul,abs_of_pos hM]
  exact mul_le_mul_of_nonneg_left (hc _ _ b.property.1).le hM.le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.offset_shift132
#print axioms PaperB.Overlap107.shift132
