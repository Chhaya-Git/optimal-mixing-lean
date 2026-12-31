module
public import PrefixBL50

@[expose] public section

/-! Iterate the extension probability to obtain a lower bound on simplicity. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50
namespace RateBL50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open PrefixBL50 EdgeBL50

def base (d m : ℕ) := 2*((d:ℝ)+1)*d/(2*m)

lemma decay {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) : exp (-2*a) ≤ 1-a := by
  rw [neg_mul,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith : 0 ≤ 1-a))
  nlinarith

variable (hd : 0 < d) (hm : n*d = 2*m) (hn : 4*(d+1) ≤ n)
include hd hm hn

lemma positive : 0 < m := by
  have : 0 < n*d := Nat.mul_pos (by omega) hd
  omega

omit hd in
lemma fit : 2*(2*(d+1)*d) ≤ 2*m := by
  linarith only [Nat.mul_le_mul_right d hn,hm]

lemma price : exp (-2*base d m)*(↑(2*m:ℕ):ℝ) ≤ ↑(2*m-2*(d+1)*d:ℕ) := by
  have hp := positive hd hm hn
  have ht := fit hm hn
  have he : base d m ≤ 1/2 := by
    unfold base
    field_simp
    have hh : 2*(2*((d:ℝ)+1)*d) ≤ 2*m := by exact_mod_cast ht
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_right (decay (by unfold base; positivity) he)
    (Nat.cast_nonneg (2*m))).trans_eq ?_
  rw [Nat.cast_sub (by omega),base]
  push_cast
  field_simp

lemma iterate (V : Type*) [Fintype V] (S : Finset (Fin m)) :
    ((words V d m).card:ℝ)*exp (-2*base d m)^S.card ≤ (tested V d S).card := by
  induction S using Finset.induction_on with
  | empty =>
    have he : tested V d (∅ : Finset (Fin m)) = words V d m := by
      ext w
      simp [tested,Simple,Set.InjOn]
    simp [he]
  | @insert i S hi ih =>
    have hp := positive hd hm hn
    have hs := Nat.cast_le (α:=ℝ) |>.mpr (step V d hi)
    rw [Nat.cast_mul,Nat.cast_mul (tested V d (insert i S)).card] at hs
    rw [card_insert_of_notMem hi,pow_succ,← mul_assoc]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (↑(2*m:ℕ):ℝ))
    rw [mul_assoc]
    exact (mul_le_mul ih (price hd hm hn) (by positivity) (by positivity)).trans hs

omit hd hm hn in
theorem bound (V : Type*) [Fintype V] (hd : 0 < d)
    (hm : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V) :
    ((words V d m).card:ℝ)*exp (-4*(d:ℝ)^2) ≤
      (tested V d (univ : Finset (Fin m))).card := by
  have he := iterate hd hm hn V univ
  rw [card_univ,Fintype.card_fin,← exp_nat_mul] at he
  have hp := positive hd hm hn
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)).trans he
  have ht : (m:ℝ)*(-2*base d m) = -2*((d:ℝ)+1)*d := by unfold base;field_simp
  have hu : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [ht]
  nlinarith

end RateBL50
#print axioms RateBL50.bound
