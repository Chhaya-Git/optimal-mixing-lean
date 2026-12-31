module
public import Table50Replay

@[expose] public section

/-! Numerical consequences of the off-band threshold, allowing all q up to 2d. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace RangeF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}

def limit (ℓ : ℝ) := ℓ-2*log ℓ+log 2-1/10
def gap (d q : ℕ) (ℓ : ℝ) := limit ℓ-(d:ℝ)/q
def threshold (ℓ : ℝ) := ⌊ℓ/1000⌋₊

structure Range (n d q : ℕ) (ℓ : ℝ) : Prop where
  data : Data n d ℓ
  size : (d:ℝ)^6 ≤ n
  colors : 0 < q
  upper : q ≤ 2*d
  off : (d:ℝ)/q ≤ limit ℓ

namespace Range
variable (H : Range n d q ℓ)
include H

lemma hq : 0 < (q:ℝ) := Nat.cast_pos.mpr H.colors
lemma log : 1 ≤ Real.log ℓ ∧ 102400*Real.log ℓ ≤ ℓ := DensityM50.logarithm H.data
lemma excess : 0 ≤ gap d q ℓ := sub_nonneg.mpr H.off
lemma ratio : (d:ℝ)/q ≤ ℓ := by
  refine H.off.trans ?_
  unfold limit
  linarith [H.log.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma order : (d:ℝ) ≤ ℓ*q := (div_le_iff₀ H.hq).mp H.ratio

lemma large : 1000*ℓ+1 ≤ q := by
  have hp := H.data.hℓ
  have hd := H.data.large
  have he := pow_le_pow_right₀ (by linarith [H.data.hl] : 1 ≤ ℓ)
    (by decide : 2 ≤ 4)
  apply le_of_mul_le_mul_left _ hp
  linarith only [H.order,hd,he,le_self_pow₀ (by linarith [H.data.hl] : 1 ≤ ℓ)
    (by decide : 2 ≠ 0),hp]

lemma many : 1 < q := by
  exact_mod_cast (show 1 < (q:ℝ) by linarith [H.large,H.data.hℓ])

lemma price : (d:ℝ)/((q:ℝ)-1) ≤ (d:ℝ)/q + 1/1000 := by
  have he : 0 < (q:ℝ)-1 := by linarith [H.large,H.data.hℓ]
  have hq := H.hq
  field_simp
  linarith only [H.order,mul_le_mul_of_nonneg_right H.large hq.le]

end Range
end RangeF50
#print axioms RangeF50.Range.price
