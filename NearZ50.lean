module
public import HitZ50

@[expose] public section

/-! Vacancy and poor-list rate estimates when at least 99 percent of the colours remain. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace NearZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open WindowZ50

variable (H : Range n d q ℓ) (hk : 99/100*(q:ℝ) ≤ k)
include H hk

lemma exposure :
    99/100*(ℓ/2)*exp (gap d q ℓ+97/1000) ≤ mean d k (ceiling k q ℓ 1) := by
  let u := gap d q ℓ+97/1000
  have hd := H.data.hd
  have hp := H.data.hℓ
  have ht : -limit ℓ - 3/1000 + gap d q ℓ ≤
      -(d:ℝ)*ceiling k q ℓ 1/((k:ℝ)-1) := by
    unfold gap
    rw [neg_mul,neg_div]
    linarith only [HitZ50.near H hk]
  have he : -limit ℓ - 3/1000 + gap d q ℓ = -ℓ + 2*log ℓ - log 2 + u := by
    unfold limit u
    ring
  rw [he] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (Nat.cast_nonneg k))
  rw [exp_add _ u,exp_sub,exp_add (-ℓ),exp_neg,H.data.log,exp_log (by norm_num : (0:ℝ)<2),
    show exp (2*log ℓ) = ℓ^2 by rw [two_mul,exp_add,exp_log hp,pow_two]]
  change 99/100*(ℓ/2)*exp u ≤ _
  field_simp
  linarith only [H.order,mul_le_mul_of_nonneg_right hk hp.le]

lemma vacant :
    542/1000*ℓ + gap d q ℓ ≤ mean d k (ceiling k q ℓ 1) := by
  have hp := H.data.hℓ
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (gap d q ℓ+97/1000))
    (show 0 ≤ 99/100*(ℓ/2) by positivity)
  linarith only [he,exposure H hk,hp,H.excess,mul_le_mul_of_nonneg_right H.data.hl H.excess]

lemma rate_bound :
    530/1000*ℓ + 9/10*gap d q ℓ ≤ rate d k (threshold ℓ) 10 (ceiling k q ℓ 1) := by
  have hm := vacant H hk
  have ht : (threshold ℓ:ℝ) ≤ ℓ/1000 := Nat.floor_le (by linarith [H.data.hℓ])
  have he := mul_le_mul (show 999/1000 ≤ 1-exp (-10) by linarith [RateF50.decay]) hm
    (by linarith [H.excess,H.data.hℓ]) (by linarith [RateF50.decay])
  unfold rate
  linarith only [ht,he,H.excess,H.data.hℓ]

lemma positive : 0 ≤ rate d k (threshold ℓ) 10 (ceiling k q ℓ 1) :=
  le_trans (by linarith [H.data.hℓ,H.excess]) (rate_bound H hk)

end NearZ50
#print axioms NearZ50.rate_bound
