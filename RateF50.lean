module
public import RangeF50

@[expose] public section

/-! The mean number of vacant colours gives a strict margin over the colouring count. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace RateF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}
open RangeF50

variable (H : Range n d q ℓ)
include H

lemma exposure :
    ℓ/2*exp (gap d q ℓ+99/1000) ≤ mean d q := by
  let u := gap d q ℓ+99/1000
  have hq := H.hq
  have hd := H.data.hd
  have hp := H.data.hℓ
  have ht : -limit ℓ - 1/1000 + gap d q ℓ ≤ -(d:ℝ)/((q:ℝ)-1) := by
    unfold gap
    rw [neg_div]
    linarith only [H.price]
  have he : -limit ℓ - 1/1000 + gap d q ℓ = -ℓ + 2*log ℓ - log 2 + u := by
    unfold limit u
    ring
  rw [he] at ht
  have hu := mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) hq.le
  refine le_trans ?_ (hu.trans (MeanO50.exponential H.many d))
  rw [exp_add _ u,exp_sub,exp_add (-ℓ),exp_neg,H.data.log,exp_log (by norm_num : (0:ℝ)<2),
    show exp (2*log ℓ) = ℓ^2 by rw [two_mul,exp_add,exp_log hp,pow_two]]
  change ℓ/2*exp u ≤ _
  field_simp
  linarith only [H.order]

lemma mean_bound : 549/1000*ℓ + gap d q ℓ ≤ mean d q := by
  have hp := H.data.hℓ
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (gap d q ℓ+99/1000))
    (show 0 ≤ ℓ/2 by positivity)
  linarith only [he,exposure H,hp,H.excess,mul_le_mul_of_nonneg_right H.data.hl H.excess]

omit H in
lemma decay : exp (-10) ≤ 1/1000 := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) 10
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

lemma rate_bound : 537/1000*ℓ + 9/10*gap d q ℓ ≤ rate d q (threshold ℓ) 10 := by
  have hm := mean_bound H
  have ht : (threshold ℓ:ℝ) ≤ ℓ/1000 := Nat.floor_le (by linarith [H.data.hℓ])
  have he := mul_le_mul (show 999/1000 ≤ 1-exp (-10) by linarith [decay]) hm
    (by linarith [H.excess,H.data.hℓ]) (by linarith [decay])
  unfold rate
  linarith only [ht,he,H.excess,H.data.hℓ]

lemma rate_nonneg : 0 ≤ rate d q (threshold ℓ) 10 :=
  le_trans (by linarith [H.data.hℓ,H.excess]) (rate_bound H)

end RateF50
#print axioms RateF50.rate_bound
