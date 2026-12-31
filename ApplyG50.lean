module
public import ChargeG50

@[expose] public section

/-! Uniform and marked coarse tails now follow from the two
empirical averages of inverse length and singleton incidence. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace ApplyG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

open MomentG50
variable {κ δ : ℝ}

def ordinary (G : Network V) (L : V → Finset C) (B ℓ : ℝ) :=
  mass (fun s : LState G L => ¬input B ℓ s) ≤ 1/512 * Fintype.card (LState G L)

def weighted (u B ℓ : ℝ) (f : LState G L → ℝ) :=
  ChargeG50.lost u f (fun _ _ => input B ℓ)

variable (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hB : 0 ≤ B) (hr : cap (B+1) ≤ P) (hc : 2*cap P ≤ ℓ)

include H h hb hn hB hr hc

theorem unmarked (x : V) (he : ordinary G L B ℓ) :
    ReduceB50.ordinary G L P ℓ := by
  have hp := ChargeG50.unmarked H.min hn x _ _ (ReciprocalG50.test H h hb hn hB hr hc x)
  have h2 : (Fintype.card (LState G L):ℝ)/ℓ ≤ 1/512 * Fintype.card (LState G L) := by
    rw [div_le_iff₀ H.pos]
    linarith only [mul_le_mul_of_nonneg_right (show 512 ≤ ℓ by linarith [H.min])
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L)))]
  unfold ordinary at he
  unfold ReduceB50.ordinary
  linarith only [he,hp,h2]

variable (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
include hban hκ hk hδ hm

theorem loss :
    ReduceB50.weighted (κ*ℓ) P ℓ f ≤
      weighted (κ*ℓ) B ℓ f + 2/ℓ * Rates49.energy (κ*ℓ) f :=
  ChargeG50.marked H hn hκ hk f hδ hm (fun _ _ => input B ℓ)
    (fun _ _ => coarse P ℓ) (fun x i =>
      ReciprocalG50.test (Moves49.frame H hban x i) h hb hn hB hr hc x)

theorem marked (he : weighted (κ*ℓ) B ℓ f ≤ 1/512 * Rates49.energy (κ*ℓ) f) :
    ReduceB50.weighted (κ*ℓ) P ℓ f ≤ 1/256 * Rates49.energy (κ*ℓ) f := by
  refine (loss H h hb hn hB hr hc hban hκ hk f hδ hm).trans ?_
  have h1 : 2/ℓ ≤ 1/512 := by rw [div_le_iff₀ H.pos]; linarith [H.min]
  linarith only [he,mul_le_mul_of_nonneg_right h1 (Graph49.energy_nn (κ*ℓ) f)]

end ApplyG50
#print axioms ApplyG50.unmarked
#print axioms ApplyG50.loss
#print axioms ApplyG50.marked
