module
public import WordsBP50

@[expose] public section

/-! Simplicity and histogram losses fit in the slack above the small-set threshold. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB TiltBO50 ScalarBO50 TailBO50 EnsembleY50 RangeF50
namespace PayBP50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s q : ℕ} {ℓ r x y u B z : ℝ}

def floor (n d : ℕ) := (n:ℝ)/(d:ℝ)^3

variable (H : Range n d q ℓ)
include H

lemma low : (d:ℝ)^2 ≤ floor n d := by
  have hd : 1 ≤ (d:ℝ) := by linarith [H.data.hl,H.data.high]
  rw [floor,le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ hd (by decide : 2+3 ≤ 6)).trans H.size

lemma unit : 1 ≤ floor n d := by
  have hd : 1 ≤ (d:ℝ) := by linarith [H.data.hl,H.data.high]
  exact (one_le_pow₀ hd).trans (low H)

lemma price (h : n*d=2*m) (hi : Fintype.card I ≤ 9*d) :
    budget I m ≤ 9*floor n d := by
  have hd := H.data.hd
  have hn := H.data.hn
  have he : 1 ≤ (d:ℝ) := by linarith [H.data.hl,H.data.high]
  have hh : (n:ℝ)*d=2*m := by exact_mod_cast h
  have hm : 1+log (2*(2*(m:ℝ))+1) ≤ (n:ℝ)/d^5 := by
    rw [← hh,← mul_assoc]
    exact BudgetBK50.logarithm H
  have hi' : (Fintype.card I:ℝ) ≤ 9*d := by exact_mod_cast hi
  unfold budget ModeBE50.price
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hp : 0 ≤ log (2*(2*(m:ℝ))+1) := log_nonneg (by simp)
  refine (mul_le_mul hi' hm (by positivity) (by positivity)).trans ?_
  unfold floor
  field_simp
  linarith

lemma support (hi : Fintype.card I ≤ 9*d) :
    (n:ℝ)*(Fintype.card I*exp (-(8*ℓ))) ≤ 9*floor n d := by
  have hd := H.data.hd
  have hn := H.data.hn
  have he : 1 ≤ (d:ℝ) := by linarith [H.data.hl,H.data.high]
  have hi' : (Fintype.card I:ℝ) ≤ 9*d := by exact_mod_cast hi
  have ht : exp (8*ℓ) = (d:ℝ)^8 := by
    rw [← H.data.log]; simpa using exp_natCast_mul 8 ℓ
  rw [exp_neg,ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi' (by positivity)) hn.le).trans ?_
  unfold floor
  field_simp
  linarith [one_le_pow₀ (n:=4) he]

theorem payment (h : n*d=2*m) (hi : Fintype.card I ≤ 9*d) (hs : floor n d ≤ x) :
    4*(d:ℝ)^2 + budget I m - 128*ℓ*x ≤ -10*(floor n d*ℓ) - 8*ℓ*x := by
  have hp := unit H
  linarith only [price H h hi,low H,hp,mul_le_mul_of_nonneg_left hs H.data.hℓ.le,
    mul_le_mul_of_nonneg_left H.data.hl (by linarith : 0 ≤ floor n d)]

end PayBP50
#print axioms PayBP50.payment
