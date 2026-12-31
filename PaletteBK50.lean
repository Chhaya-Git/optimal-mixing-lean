module
public import TailBJ50

@[expose] public section

/-! Two thirds of the ambient palette suffice for the pairing estimate. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 RangeF50 CancelBG50
namespace PaletteBK50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k q : ℕ} {ℓ z a b c : ℝ}

def count (q : ℕ) := 2*q/3

variable (H : Range n d q ℓ)
include H

lemma window : 13*(q:ℝ)/20 ≤ count q ∧ (count q:ℝ) ≤ 2*q/3 := by
  have hq : 1000 ≤ q := by exact_mod_cast (show 1000 ≤ (q:ℝ) by
    linarith only [H.large,H.data.hl])
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 20)]
    unfold count
    exact_mod_cast (show 13*q ≤ 2*q/3*20 by omega)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  unfold count
  exact_mod_cast (show 2*q/3*3 ≤ 2*q by omega)

lemma large : 100*ℓ ≤ count q := by linarith only [(window H).1,H.large,H.data.hl]

lemma small : count q ≤ 2*d := by have := H.upper; unfold count; omega

lemma enough : 2*count q^2 ≤ n := by
  have hd : 3 ≤ (d:ℝ) := by linarith [H.data.hl,H.data.high]
  have h₁ : 8 ≤ (d:ℝ)^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hd 4]
  have he : 2*(count q:ℝ)^2 ≤ (n:ℝ) := by
    have hs : (count q:ℝ) ≤ 2*d := by exact_mod_cast small H
    linarith only [H.size,pow_le_pow_left₀ (by positivity) hs 2,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg (d:ℝ))]
  exact_mod_cast he

lemma logarithm : 9*ℓ/10+1 ≤ log ((count q:ℝ)/(8*ℓ)) := by
  have hp := H.data.hℓ
  have hl : 0 < (count q:ℝ)/(8*ℓ) := by
    have hv : 0 < (count q:ℝ) := by linarith [large H]
    positivity
  have h₁ : (d:ℝ)/(16*ℓ^2) ≤ (count q:ℝ)/(8*ℓ) := by
    field_simp
    linarith only [H.order,mul_le_mul_of_nonneg_left (window H).1 hp.le,H.data.hd]
  have hd := H.data.hd
  have he := log_le_log (by positivity) h₁
  rw [log_div hd.ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow,
    ← H.data.log,log_exp,Nat.cast_ofNat] at he
  linarith only [he,H.log.2,H.data.hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

theorem fit : Admissible (count q) d ℓ := by
  have hp := H.data.hℓ
  have hk : 100 ≤ (count q:ℝ) := by linarith only [large H,H.data.hl]
  have he : 99/100 ≤ FirstBF50.ratio (count q) := by
    unfold FirstBF50.ratio
    have ht := one_div_le_one_div_of_le (by norm_num) hk
    linarith only [ht]
  refine ⟨by exact_mod_cast (show 2 ≤ (count q:ℝ) by linarith),
    ⟨logarithm H,by linarith [large H],by linarith [H.data.hl]⟩,?_⟩
  unfold PenaltyBG50.charge
  have hh := mul_le_mul_of_nonneg_left (window H).1 hp.le
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he 2)
    (by positivity : 0 ≤ ℓ*count q)
  linarith only [H.order,hh,ht,H.data.hd]

end PaletteBK50
#print axioms PaletteBK50.fit
