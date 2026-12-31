module
public import EdgeLoss92

@[expose] public section

namespace PaperB.Tables92
open Real

/-- The heavy colours force enough missing labels even after excluding
the source colour. -/
theorem heavy_scale {ℓ K r f d : ℝ} (hl : K ≤ ℓ) (hK : 2 ≤ K)
    (hr : 0 ≤ r) (hr' : r ≤ ℓ) (hf : 0 < f) (hd : 0 < d)
    (hbig : 10^8 ≤ (K-1)*f) (hscale : ℓ^2/4 ≤ d*exp (-r)) :
    300000*ℓ ≤ exp (-r-1)*((K-1)/(r+K))*(d*f/4) - 1 := by
  have he : 1/4 ≤ exp (-1) := by
    have hh : 1/2 ≤ exp (-1/2) := by linarith only [add_one_le_exp (-1/2)]
    have hp := mul_self_le_mul_self (by norm_num) hh
    rw [← exp_add, show (-1:ℝ)/2 + -1/2 = -1 by norm_num] at hp
    linarith only [hp]
  have hbase : ℓ^2/16 ≤ d*exp (-r-1) := by
    rw [sub_eq_add_neg, exp_add, ← mul_assoc]
    linarith only [mul_le_mul hscale he (by norm_num) (by positivity)]
  have hk₀ : 0 < K-1 := by linarith only [hK]
  have hd₀ : 0 < r+K := by linarith only [hr, hK]
  have hprod := mul_le_mul hbig hbase (by positivity) (by positivity)
  have hcut : (300000*ℓ+1)*(r+K) ≤ 300001*ℓ*(2*ℓ) := by
    apply mul_le_mul _ _ hd₀.le (by linarith only [hl,hK])
    · linarith only [hl,hK]
    · linarith only [hl,hr']
  rw [le_sub_iff_add_le, ← mul_div_assoc (exp (-r-1)) (K-1) (r+K), div_mul_eq_mul_div, le_div_iff₀ hd₀]
  linarith only [hprod, hcut, sq_nonneg ℓ]

/-- The light-colour bound needs only the exponential scale and enough
flexible users to pay for deleting one label. -/
theorem light_scale {ℓ K r f d : ℝ} (hf : 0 < f)
    (hscale : ℓ^2/4 ≤ d*exp (-r)) (hroom : 8*(r+K) ≤ d*f) :
    4*(exp (-K-1)*f/128*ℓ^2) ≤ exp (-r-K-1)*(d*f/4-(r+K)) := by
  have h₁ := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ exp (-K-1)*f/8 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show d*f/8 ≤ d*f/4-(r+K) by linarith only [hroom])
    (exp_pos (-r-K-1)).le
  rw [show -r-K-1 = -r + (-K-1) by ring, exp_add] at h₂ ⊢
  linarith only [h₁, h₂]

end PaperB.Tables92
#print axioms PaperB.Tables92.heavy_scale
#print axioms PaperB.Tables92.light_scale
