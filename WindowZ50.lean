module
public import Restricted50Replay

@[expose] public section

/-! Separate the two deletion regimes and determine the hit-probability ceiling from the available palette. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace WindowZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
def shrink (n q a k : ℕ) := ((n:ℝ)+4*a)*q ≤ 5*k*(n:ℝ)

def ceiling (k q : ℕ) (ℓ c : ℝ) := c*k/(q:ℝ) + slack ℓ

def tiny (ℓ : ℝ) := 1/ℓ^10

variable (H : Range n d q ℓ)
include H

lemma full (ha : a ≤ n) (hs : ((n:ℝ)+4*a)*q ≤ 5*k*(n:ℝ)) :
    a ≤ (ceiling k q ℓ 1 - slack ℓ)*n := by
  have hq := H.hq
  rw [ceiling,add_sub_cancel_right,one_mul]
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_right ha hq.le]

lemma near (ha : 99/100*(n:ℝ) ≤ a) (hs : ((n:ℝ)+4*a)*q ≤ 5*k*(n:ℝ)) :
    99/100*(q:ℝ) ≤ k := by
  apply le_of_mul_le_mul_right _ H.data.hn
  linarith only [hs,mul_le_mul_of_nonneg_right ha H.hq.le,
    mul_nonneg H.data.hn.le H.hq.le]

lemma far (ha : a ≤ 99/100*(n:ℝ)) (hs : ((n:ℝ)+4*a)*q ≤ 5*k*(n:ℝ)) :
    a ≤ (ceiling k q ℓ (999/1000) - slack ℓ)*n := by
  have hq := H.hq
  rw [ceiling,add_sub_cancel_right]
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_right ha hq.le,
    mul_nonneg H.data.hn.le H.hq.le]

lemma colors (ha : 0 ≤ a) (hs : ((n:ℝ)+4*a)*q ≤ 5*k*(n:ℝ)) :
    (q:ℝ)/5 ≤ k := by
  apply le_of_mul_le_mul_right _ H.data.hn
  linarith only [hs,mul_nonneg ha H.hq.le]

lemma many (hk : (q:ℝ)/5 ≤ k) : 1 < k := by
  exact_mod_cast (show 1 < (k:ℝ) by linarith [H.large,H.data.hl])

lemma counted : allowance ℓ ≤ 1/1000 ∧ allowance ℓ ≤ tiny ℓ/2 := by
  have hp := H.data.hℓ
  have he : 1 ≤ ℓ := by linarith [H.data.hl]
  unfold allowance tiny
  constructor <;> field_simp
  · linarith only [H.data.hl,le_self_pow₀ he (by decide : 12 ≠ 0)]
  nlinarith [H.data.hl]

end WindowZ50
#print axioms WindowZ50.near
#print axioms WindowZ50.far
