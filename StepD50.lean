module
public import GridD50

@[expose] public section

/-! A single empirical test suffices for the sum of reciprocals
and the count of singleton lists. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace StepD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open DeviationD50 GridD50
variable {m N : ℕ}

lemma input_of_limits (D : params ℓ b m N) (s : LState G L)
    (ht : PriceD50.limits (MomentG50.price s) ℓ (b/ℓ) N) :
    MomentG50.input (6*b) ℓ s := by
  refine ⟨(PriceD50.sum D.schedule ht (fun y => (MomentG50.bounds s y).2)).trans_eq
    (by ring),?_⟩
  refine le_trans ?_ ((ht N le_rfl).trans (ScalesD50.last D.schedule (Nat.cast_nonneg _)))
  refine sum_le_sum fun v _ => ?_
  by_cases h : MomentG50.single s v
  · have ha : (act L s v).card = 1 :=
      le_antisymm h (Nat.succ_le_of_lt (Nat.cast_pos.mp (Rates49.size s v)))
    have he : ScalesD50.price (b/ℓ) N < MomentG50.price s v := by
      rw [MomentG50.price,ha,Nat.cast_one,div_one]
      exact D.schedule.short
    rw [ind_pos h,ind_pos he]
  rw [ind_neg h]
  exact ind_nonneg _

theorem test (H : Frame G L ℓ K) (D : params ℓ b m N) (g : grid G L ℓ b m N x)
    (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬MomentG50.input (6*b) ℓ s) ≤
      tau V ℓ * (part F (fun s => ¬start m s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F := by
  refine TestG50.test H x m (anomaly ℓ m x) (start m) _ (probability H.pos m x) ?_ F
  intro s hs he
  exact le_of_not_ge fun ht => he (input_of_limits D s (levels D g s hs ht))

end StepD50
#print axioms StepD50.input_of_limits
#print axioms StepD50.test
