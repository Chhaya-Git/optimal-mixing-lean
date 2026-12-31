module
public import BlocksJ50

@[expose] public section

/-! The full off-band exceptional probability is small for n at least d to the twelfth power. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 ScopeH50 RangeF50 RegimeF50
namespace ErrorJ50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m J : ℕ} {ℓ β p r s : ℝ}
open SizeG50 PaperB.Network
variable (H : Data n d ℓ)
include H

lemma geometry (hs : (d:ℝ)^12 ≤ n) :
    cost n d 8 2 + cost n d 2 1/((n:ℝ)/2048) ≤ 1/(d:ℝ) := by
  have hd := H.hd
  have hn := H.hn
  have h : (d:ℝ)^4 ≤ (d:ℝ)^11 := pow_le_pow_right₀ (by linarith [H.hl,H.high]) (by decide)
  norm_num [cost,EdgesG50.scale]
  field_simp
  linarith only [h,hs,
    mul_le_mul_of_nonneg_right (H.min.trans H.high) (by positivity : 0 ≤ (d:ℝ)^11)]

lemma sparse (hs : (d:ℝ)^12 ≤ n) : 2*d*ℓ^13/n ≤ 1/(d:ℝ) := by
  have hd := H.hd
  have hp := H.hℓ
  have hn := H.hn
  have hu : 10^6 * ℓ^13 ≤ (d:ℝ) := H.log ▸ MarginU50.power H.min (by decide : 13 ≤ 100)
  have ht : (d:ℝ)^3 ≤ (d:ℝ)^12 := pow_le_pow_right₀ (by linarith [H.hl,H.high]) (by decide)
  field_simp
  linarith only [hs,ht,mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ)),pow_pos hd 3]

theorem error (hs : (d:ℝ)^12 ≤ n) : fraction_error n d ℓ ≤ 8/(d:ℝ) := by
  have hd := H.hd
  have hp := H.hℓ
  have hn := H.hn
  have hl : ℓ ≤ ScopeH50.size n d ℓ := by
    exact le_mul_of_one_le_left hp.le H.scale_one
  have hu : ℓ ≤ n*ℓ/50 := by
    linarith only [mul_le_mul_of_nonneg_right (H.high.trans H.order) hp.le,
      mul_le_mul_of_nonneg_right H.hl hp.le,hp]
  have ht : exp (-ℓ) = 1/(d:ℝ) := by rw [exp_neg,H.log,one_div]
  have hn' : 1 ≤ n := Nat.cast_pos.mp hn
  have hf : 1/(d:ℝ)^n ≤ 1/(d:ℝ) :=
    one_div_le_one_div_of_le hd (le_self_pow₀ (by linarith [H.hl,H.high]) (by omega))
  unfold fraction_error graph_error
  rw [show 8/(d:ℝ) = 8*(1/(d:ℝ)) by ring]
  linarith only [hf,geometry H hs,sparse H hs,(exp_le_exp.mpr (neg_le_neg hl)).trans_eq ht,
    (exp_le_exp.mpr (neg_le_neg hu)).trans_eq ht]

end ErrorJ50
#print axioms ErrorJ50.error
