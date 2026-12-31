module
public import CoverB50

@[expose] public section

/-! Class sizes cannot exceed the mean by much. At least half
the colours must then be close enough to the mean from below. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace ClassesB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open QuotaB50 SiteB50 CoverB50 BalanceB50

lemma upper (h : Column50.Induced G A) (hR : 1 ≤ R) (hl : 0 < ℓ) (x : V)
    (s : LState G L) (i : C) :
    predicted R ℓ x s i ≤ mass (avoid A (block s i)) * (R/ℓ) := by
  rw [predicted,mass,sum_mul]
  refine sum_le_sum fun v _ => ?_
  rcases (p_bound R ℓ x s i v).1.eq_or_lt with he|he
  · exact he.symm.trans_le (mul_nonneg (ind_nonneg _) (by positivity))
  rw [ind_pos (supported h x s i v he),one_mul]
  unfold proj
  split_ifs with ht
  · exact (Atom50.list_cap s v i).trans (le_of_not_gt ht.2.2)
  positivity

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (s : LState G L) (hf : few R ℓ s) (hb : balance R ℓ x s)
include H hn hf hb

lemma projected (i : C) (hi : 3 * mean V C/4 ≤ (block s i).card) :
    mean V C/64 ≤ predicted R ℓ x s i := by
  obtain ⟨_,h1,h2⟩ := quota H hn
  apply hb i
  linarith only [CoverB50.long R ℓ x s i hf,hi,h1,h2]

variable (h : Column50.Induced G A) (hR : 1 ≤ R) (hw : 1/ℓ ≤ W)
    (hc : cover A (Fintype.card C) R ℓ W T)
include h hR hw hc

lemma cap (i : C) : ((block s i).card:ℝ) ≤ (1+W)*mean V C := by
  obtain ⟨ha,_,hq⟩ := quota H hn
  have h0 : 0 < W := lt_of_lt_of_le (one_div_pos.mpr H.pos) hw
  by_contra! he
  have hi : 3*mean V C/4 ≤ (block s i).card := by
    linarith only [ha,hq,he,mul_nonneg h0.le (show 0 ≤ mean V C by linarith)]
  have h1 := projected H hn s hf hb i hi
  have h2 := (upper h hR H.pos x s i).trans ((hc _ (independent h s i)).1 he.le)
  change predicted R ℓ x s i ≤ mean V C/128 at h2
  linarith only [ha,hq,h1,h2]

theorem half (hi : mass (isolated G) ≤ (Fintype.card V:ℝ)/ℓ) :
    (Fintype.card V:ℝ)/2 ≤ mass (near W s) * mean V C := by
  have hp : 0 < W := lt_of_lt_of_le (one_div_pos.mpr H.pos) hw
  have h1 (i : C) : ((block s i).card:ℝ) ≤
      (1-3*W)*mean V C + ind (near W s i) * (4*W*mean V C) := by
    by_cases he : near W s i
    · rw [ind_pos he,one_mul]
      linarith only [cap H hn s hf hb h hR hw hc i]
    rw [ind_neg he,zero_mul,add_zero]
    exact le_of_not_ge he
  have h2 := sum_le_sum (s:=univ) fun i _ => h1 i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  rw [← mul_div_assoc,mul_one] at h3
  have h4 := congrArg ((1-3*W)*·) (QuotaB50.identity V C H.hq)
  apply le_of_mul_le_mul_left _ hp
  unfold mass
  linarith only [h2,h3,h4,total s,hi]

end ClassesB50
#print axioms ClassesB50.projected
#print axioms ClassesB50.half
