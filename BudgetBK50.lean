module
public import PaletteBK50

@[expose] public section

/-! The logarithmic pairing costs are absorbed by n divided by degree squared. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 RangeF50 CancelBG50
namespace BudgetBK50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k q : ℕ} {ℓ z a b c : ℝ}

open TailBJ50

def unitCost (n d : ℕ) := (n:ℝ)/d^2

def rate (n d : ℕ) (ℓ : ℝ) := (n:ℝ)/(d*ℓ^26)

def tilt (d : ℕ) (ℓ : ℝ) := 1/(64*d*ℓ^13)

variable (H : Range n d q ℓ)
include H

lemma logarithm : 1+log (2*(n:ℝ)*d+1) ≤ (n:ℝ)/d^5 := by
  have hp := H.data.hℓ
  have hd := H.data.hd
  have hn := H.data.hn
  have hl : (d:ℝ) ≥ 7*ℓ+5 := by
    linarith only [H.data.large,H.data.hl,le_self_pow₀
      (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 4 ≠ 0)]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/d^6)
  rw [log_div hn.ne' (by positivity),log_pow,← H.data.log,log_exp,Nat.cast_ofNat] at ht
  rw [H.data.log] at ht
  have he : 1 ≤ (n:ℝ)*d := one_le_mul_of_one_le_of_one_le (by linarith [H.data.order]) (by linarith)
  have hu := log_le_log (by positivity : 0 < 2*(n:ℝ)*d+1)
    (show 2*(n:ℝ)*d+1 ≤ 3*(n:ℝ)*d by linarith)
  have hh : log (d:ℝ) = ℓ := by rw [← H.data.log,log_exp]
  rw [log_mul (by positivity) hd.ne',log_mul (by norm_num) hn.ne',hh] at hu
  have hv : 1 ≤ (n:ℝ)/d^6 := (one_le_div (by positivity)).mpr H.size
  have hm := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ (d:ℝ)-1)
  have hy : (d:ℝ)*(n/d^6) = (n:ℝ)/d^5 := by field_simp
  linarith only [ht,hu,hm,hy,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

lemma square : (d:ℝ)^2 ≤ unitCost n d := by
  have hd : 1 ≤ (d:ℝ) := by linarith [H.data.hl,H.data.high]
  rw [unitCost,le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ hd (by decide : 2+2 ≤ 6)).trans H.size

lemma budget (hk : k ≤ 2*d) : loss n d k ≤ 32*unitCost n d := by
  have hd := H.data.hd
  have hs : (k:ℝ) ≤ 2*d := by exact_mod_cast hk
  have he : 6+2*(d:ℝ) ≤ 8*d := by linarith [H.data.high,H.data.hl]
  have ht : 0 ≤ log (2*(n:ℝ)*d+1) := log_nonneg (by simp [show (0:ℝ) ≤ 2*n*d by positivity])
  refine (mul_le_mul (mul_le_mul he (pow_le_pow_left₀ (by positivity) hs 2)
    (by positivity) (by positivity)) (logarithm H) (by positivity) (by positivity)).trans_eq ?_
  unfold unitCost
  field_simp
  ring

lemma scale : 10^6*unitCost n d ≤ rate n d ℓ := by
  have hd := H.data.hd
  have hn := H.data.hn
  have hp := H.data.hℓ
  unfold unitCost rate
  field_simp
  exact H.data.log ▸ MarginU50.power H.data.min (by decide : 26 ≤ 100)

lemma positive : 0 < tilt d ℓ ∧ tilt d ℓ ≤ 1/4 := by
  have hp := H.data.hℓ
  have hd := H.data.hd
  unfold tilt
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  have h : 1 ≤ (d:ℝ)*ℓ^13 := one_le_mul_of_one_le_of_one_le
    (by linarith [H.data.high,H.data.hl]) (one_le_pow₀ (by linarith [H.data.hl]))
  linarith only [h]

end BudgetBK50
#print axioms BudgetBK50.budget
#print axioms BudgetBK50.scale
