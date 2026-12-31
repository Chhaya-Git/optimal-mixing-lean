module
public import Last153

@[expose] public section

/-! A fixed deterministic error tending to zero in the exponential rate works simultaneously for all positive palettes. The logarithmic window below can grow arbitrarily slowly. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q m n a b : ℕ}

def within153 (w : ℕ → ℝ) (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, positive137 d q → Y115 q G ≠ 0 ∧
    |log (Y115 q G) - (n:ℝ)*Draw84.rate d q| < w n

theorem slow153 (hl : 10^36 ≤ log (d:ℝ)) {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    likely137 d (within153 w d) := by
  refine tendsto_order.mpr ⟨?_,fun r hr => Eventually.of_forall fun n =>
    (unit137 d (within153 w d n)).trans_lt hr⟩
  intro r hr
  obtain ⟨B,_,hB⟩ := tight147 hl (sub_pos.mpr hr)
  have hd : 0 < d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  filter_upwards [hB,graphs_exist138 hd,
    (hw.eventually (eventually_ge_atTop B)).filter_mono (evenSizes115.le d)] with n h hn hw'
  have hm := complement135 d
    (fun G : Network (Fin n) => ∃ q, positive137 d q ∧ outlier147 d q B G) hn
  refine lt_of_lt_of_le (b:=uniform d (fun G : Network (Fin n) =>
    ¬ ∃ q, positive137 d q ∧ outlier147 d q B G)) ?_ (umono135 d ?_)
  · rw [hm]
    linarith only [h]
  intro G hg q hq
  have hh : ¬outlier147 d q B G := fun hbad => hg ⟨q,hq,hbad⟩
  exact ⟨(not_or.mp hh).1,(lt_of_not_ge (not_or.mp hh).2).trans_le hw'⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.slow153
