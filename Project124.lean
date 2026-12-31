module
public import Pattern124

@[expose] public section

/-! A uniform lower bound on the fraction of simple deals among the deals realising one large covering colouring. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50 MoveBL50 HistBE50
variable {V : Type} [Fintype V] {n d q m : ℕ} {W : Finset (Slots m → V)}
    {c : V → Fin q} {g : Slots m → Fin q}

theorem deals124 [Nonempty V] (hq : 0 < q) (hm : Fintype.card V*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V) (h : large124 c) :
    prob (fun e : Deals V d m => valid124 c (source e)) * simpleCost124 d q ≤
      prob (fun e : Deals V d m => valid124 c (source e) ∧ Simple (source e) univ) := by
  rw [ChoiceBM50.projection hm (valid124 c),
    ChoiceBM50.projection hm (fun w => valid124 c w ∧ Simple w univ),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (pattern124 hq hm hbig h).trans_eq ?_
  congr 3

end PaperB.Overlap107
#print axioms PaperB.Overlap107.deals124
