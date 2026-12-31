module
public import ReciprocalGraph50

@[expose] public section

/-! One test detects every substantial downward deviation from the
predicted list length, simultaneously over all scales. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace DeviationD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open Marked44

def forecast (m : ℕ) (x v : V) (s : LState G L) := Z L m (Shape45.S G v v x) s v

def anomaly (ℓ : ℝ) (m : ℕ) (x v : V) (s : LState G L) :=
  320 * log ℓ ≤ forecast m x v s ∧
    ((act L s v).card:ℝ) ≤ forecast m x v s / 2

lemma const (m : ℕ) (v : V) {s t : LState G L}
    (h : TestG50.lab G L x m v t = TestG50.lab G L x m v s) :
    forecast m x v t = forecast m x v s := by
  unfold forecast
  rw [← mean_act L m (Shape45.S_indep G v v x) (Shape45.S_sub G v v x),
    ← mean_act L m (Shape45.S_indep G v v x) (Shape45.S_sub G v v x)]
  exact Copy50.const _ _ h

lemma probability (hl : 0 < ℓ) (m : ℕ) (x v : V) (s : LState G L) :
    (Fibre44.redraw (TestG50.lab G L x m v)).hit (anomaly ℓ m x v) s ≤ 1/ℓ^20 := by
  let D := TestG50.lab G L x m v
  let z := forecast m x v s
  have h1 : (Fibre44.redraw D).hit (anomaly ℓ m x v) s ≤
      (Fibre44.redraw D).hit (fun t => 320 * log ℓ ≤ z ∧
        ((act L t v).card:ℝ) ≤ (1-1/2)*z) s := by
    refine sum_le_sum fun t _ => le_of_eq ?_
    by_cases he : D t = D s
    · unfold anomaly
      rw [const m v he,show forecast m x v s/2 = (1-1/2)*z by unfold z; ring]
    rw [Fibre44.redraw_P,ind_neg he,zero_div,zero_mul,zero_mul]
  refine h1.trans ?_
  by_cases h : 320 * log ℓ ≤ z
  · simp only [h,true_and]
    refine (Marked44.marked_tail L m (Shape45.S_indep G v v x) (Shape45.S_sub G v v x) s
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans ?_
    rw [exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    norm_num
    unfold z forecast at h
    linarith only [h]
  simp only [h,false_and,Experiment.hit,ind_neg not_false,mul_zero,sum_const_zero]
  positivity

end DeviationD50
#print axioms DeviationD50.probability
