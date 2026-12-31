module
public import TestG50

@[expose] public section

/-! The conditional probability test and the spectral exceptions
together force the coarse short-list bound. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace ReciprocalG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

open MomentG50 TransferG50

variable (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hB : 0 ≤ B) (hr : cap (B+1) ≤ P) (hc : 2*cap P ≤ ℓ)

def anomaly (P ℓ : ℝ) (x v : V) (s : LState G L) :=
  flagged (TestG50.lab G L x 0 v) (fun t => small P ℓ t v) (1/ℓ^20) s

include H h hb hn hB hr hc

lemma point (x : V) (s : LState G L) (hi : input B ℓ s) (he : ¬coarse P ℓ s) :
    tau V ℓ/2 ≤ ∑ v, ind (anomaly P ℓ x v s) := by
  have hp := H.pos
  have h1 (v : V) : ind (small P ℓ s v) ≤ ind (anomaly P ℓ x v s) +
      ind (¬RowsG50.good B ℓ s v) := by
    by_cases hg : RowsG50.good B ℓ s v
    · rw [ind_neg (not_not.mpr hg),add_zero]
      by_cases hs : small P ℓ s v
      · have ha : anomaly P ℓ x v s := ⟨hs,PriceG50.row H hB hr hc s x v hg⟩
        rw [ind_pos hs,ind_pos ha]
      rw [ind_neg hs]
      exact ind_nonneg _
    rw [ind_pos hg]
    exact ((Copy50.indicator _ _).2).trans (le_add_of_nonneg_left (ind_nonneg _))
  have h2 := sum_le_sum (s:=univ) fun v _ => h1 v
  rw [sum_add_distrib] at h2
  have h3 := RowsG50.count H h hb hn s hi
  have h4 : 2*((Fintype.card V:ℝ)/ℓ^18) ≤ tau V ℓ/2 := by
    have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
    unfold tau
    field_simp
    linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 2 ≠ 0)]
  unfold coarse mass at he
  unfold mass at h3
  linarith only [h2,h3,h4,le_of_not_ge he]

theorem test (x : V) (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬coarse P ℓ s) ≤
      tau V ℓ * (part F (fun s => ¬input B ℓ s) + normSq F/ℓ) +
      4*exp ℓ * CostU50.cost x F :=
  TestG50.test H x 0 (anomaly P ℓ x) (input B ℓ) (coarse P ℓ)
    (fun _ _ => flag _ _ (by positivity) _) (point H h hb hn hB hr hc x) F

end ReciprocalG50
#print axioms ReciprocalG50.test
