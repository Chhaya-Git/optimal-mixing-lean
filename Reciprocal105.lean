module
public import Row105
public import Stage105
public import Typical105
public import Coupon105

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace High105
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P b B : ℝ}

open MomentG50 TransferG50
variable (H : Frame G L ℓ b) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hB : 0 ≤ B) (hM : 100*b*exp (4*(B+1)) ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ/Fintype.card C)))

def alarm (b ℓ : ℝ) (x v : V) (s : LState G L) :=
  flagged (TestG50.lab G L x 0 v) (fun t => Frame45.short L b t v) (1/ℓ^20) s

def coarse105 (b ℓ : ℝ) (s : LState G L) := mass (Frame45.short L b s) ≤ tau V ℓ

include H h hb hn hB hM

private lemma reciprocal_point105 (x : V) (s : LState G L) (hi : input B ℓ s) (he : ¬coarse105 b ℓ s) :
    tau V ℓ/2 ≤ ∑ v, ind (alarm b ℓ x v s) := by
  have hp := H.pos
  have h1 (v : V) : ind (Frame45.short L b s v) ≤ ind (alarm b ℓ x v s) +
      ind (¬RowsG50.good B ℓ s v) := by
    by_cases hg : RowsG50.good B ℓ s v
    · rw [ind_neg (not_not.mpr hg),add_zero]
      by_cases hs : Frame45.short L b s v
      · have ha : alarm b ℓ x v s := ⟨hs,price_row105 H hB hM s x v hg⟩
        rw [ind_pos hs,ind_pos ha]
      rw [ind_neg hs]
      exact ind_nonneg _
    rw [ind_pos hg]
    exact ((Copy50.indicator _ _).2).trans (le_add_of_nonneg_left (ind_nonneg _))
  have h2 := sum_le_sum (s:=univ) fun v _ => h1 v
  rw [sum_add_distrib] at h2
  have h3 := row_count105 H h hb hn s hi
  have h4 : 2*((Fintype.card V:ℝ)/ℓ^18) ≤ tau V ℓ/2 := by
    have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
    unfold tau
    field_simp
    linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 2 ≠ 0)]
  unfold coarse105 mass at he
  unfold mass at h3
  linarith only [h2,h3,h4,le_of_not_ge he]

theorem reciprocal_test105 (x : V) (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬coarse105 b ℓ s) ≤
      tau V ℓ * (part F (fun s => ¬input B ℓ s) + normSq F/ℓ) +
      4*exp ℓ * CostU50.cost x F :=
  transfer105 H x 0 (alarm b ℓ x) (input B ℓ) (coarse105 b ℓ)
    (fun _ _ => flag _ _ (by positivity) _) (reciprocal_point105 H h hb hn hB hM x) F

theorem reciprocal_unmarked105 (x : V) (he : ApplyG50.ordinary G L B ℓ) :
    typical G L ℓ b := by
  have hp := ChargeG50.unmarked H.min hn x _ _ (reciprocal_test105 H h hb hn hB hM x)
  have h2 : (Fintype.card (LState G L):ℝ)/ℓ ≤ 1/512 * Fintype.card (LState G L) := by
    rw [div_le_iff₀ H.pos]
    linarith only [mul_le_mul_of_nonneg_right (show 512 ≤ ℓ by linarith [H.min])
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L)))]
  unfold ApplyG50.ordinary at he
  unfold typical exceptional
  unfold coarse105 tau at hp
  simp only [not_le] at hp
  linarith only [he,hp,h2]

end High105
#print axioms High105.reciprocal_test105
#print axioms High105.reciprocal_unmarked105
