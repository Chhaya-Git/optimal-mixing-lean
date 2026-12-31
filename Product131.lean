module
public import Trace131
public import Reference131

@[expose] public section

/-! Reindex a labeling of the full cycle family as one labeling per
cycle. The factors then separate even when cycle lengths differ. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1800000

theorem turn_trace131 {B S : Type} [Fintype B] [Fintype S] [DecidableEq S]
    (T : Matrix S S ℝ) (j : B → ℕ) :
    (∑ z : pos129 j → S, ∏ i, T (z i) (z (turn129 j i))) =
      ∏ b : B, (T^(j b+1)).trace := by
  let E : (pos129 j → S) ≃ (∀ b : B, Fin (j b+1) → S) :=
    Equiv.piCurry (fun b (_ : Fin (j b+1)) => S)
  let W (b : B) (x : Fin (j b+1) → S) := ∏ i, T (x i) (x (i+1))
  calc
    _ = ∑ x : ∀ b : B, Fin (j b+1) → S, ∏ b, W b (x b) := by
      rw [←Equiv.sum_comp E]
      refine sum_congr rfl fun z _ => ?_
      rw [Fintype.prod_sigma]
      rfl
    _ = ∏ b, ∑ x, W b x := (Fintype.prod_sum W).symm
    _ = _ := prod_congr rfl fun b _ => trace131 T (j b)

theorem product131 {d q k : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d) (r : Fin k → ℕ) :
    polynomial131 (turn129 (lengths129 r)) (oneFlat114 q,oneWord114 d) =
      ((d:ℝ)*(d-1)/mOne117 q)^(Fintype.card (pos129 (lengths129 r))) *
        trace_product131 d q r := by
  simp only [polynomial131,reference131 hq hd,prod_mul_distrib,prod_const,card_univ]
  rw [←mul_sum]
  congr 1
  have h := turn_trace131 (trans116 q (theta116 d (q-1))) (lengths129 r)
  refine Eq.trans ?_ (h.trans ?_)
  · congr 2
    exact Subsingleton.elim _ _
  rw [Fintype.prod_sigma,trace_product131]
  refine prod_congr rfl fun i _ => ?_
  simp [lengths129]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.turn_trace131
#print axioms PaperB.Overlap107.product131
