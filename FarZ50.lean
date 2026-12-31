module
public import NearZ50

@[expose] public section

/-! A smaller active set yields a much larger margin in the vacancy estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace FarZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open WindowZ50

variable (H : Range n d q ℓ) (hk : (q:ℝ)/5 ≤ k)
include H hk

lemma exposure : ℓ^14/5 ≤ mean d k (ceiling k q ℓ (999/1000)) := by
  have hp := H.data.hℓ
  have hd := H.data.hd
  have ht : -ℓ + 15*log ℓ ≤ -(d:ℝ)*ceiling k q ℓ (999/1000)/((k:ℝ)-1) := by
    rw [neg_mul,neg_div]
    linarith [HitZ50.far H hk,H.log.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (Nat.cast_nonneg k))
  rw [exp_add,exp_neg,H.data.log,show exp (15*log ℓ)=ℓ^15 by
    simpa [exp_log hp] using exp_natCast_mul 15 (log ℓ)]
  field_simp
  linarith only [H.order,mul_le_mul_of_nonneg_right hk hp.le]

lemma rate_bound : 100*ℓ^12 ≤ rate d k (threshold ℓ) 10 (ceiling k q ℓ (999/1000)) := by
  have hp := H.data.hℓ
  have ht : (threshold ℓ:ℝ) ≤ ℓ/1000 := Nat.floor_le (by linarith)
  have he := mul_le_mul (show 999/1000 ≤ 1-exp (-10) by linarith [RateF50.decay])
    (exposure H hk) (by positivity) (by linarith [RateF50.decay])
  unfold rate
  linarith only [ht,he,le_self_pow₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 12 ≠ 0),
    mul_le_mul_of_nonneg_right (show 1000 ≤ ℓ^2 by nlinarith [H.data.hl])
      (pow_pos hp 12).le,pow_pos hp 12]

lemma positive : 0 ≤ rate d k (threshold ℓ) 10 (ceiling k q ℓ (999/1000)) :=
  le_trans (by have := H.data.hℓ; positivity) (rate_bound H hk)

lemma payment : 10*ℓ ≤ (tiny ℓ-allowance ℓ)*rate d k (threshold ℓ) 10 (ceiling k q ℓ (999/1000)) := by
  have hp := H.data.hℓ
  have hu : tiny ℓ/2 ≤ tiny ℓ-allowance ℓ := by linarith [(counted H).2]
  refine le_trans ?_ (mul_le_mul hu (rate_bound H hk)
    (by positivity) (by exact le_trans (by unfold tiny; positivity) hu))
  unfold tiny
  field_simp
  nlinarith [H.data.hl]

end FarZ50
#print axioms FarZ50.payment
