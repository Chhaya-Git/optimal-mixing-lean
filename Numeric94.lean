module
public import Boost93

@[expose] public section

namespace PaperB.Redraw93
open Real

theorem tail_small {ℓ a : ℝ} (hl : 0 < ℓ) (ha : 160000 ≤ releaseRate*a*ℓ) :
    exp (-(releaseRate*a*ℓ/16)) ≤ 1/10000 := by
  have _ := hl
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [ha, add_one_le_exp (releaseRate*a*ℓ/16)]

theorem bad_budget {n d ℓ q : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (hl : 100 ≤ ℓ)
    (hq : 1 ≤ q) (hqd : q ≤ d) :
    n/(d*ℓ^10) ≤ n/10000 ∧ 1/(q*ℓ^2) ≤ 1/1000 ∧
    n/(d*ℓ^2) ≤ 1/(q*ℓ^2)*n ∧ n/(d*ℓ^2) ≤ n := by
  have hℓ : 1 ≤ ℓ := by linarith
  have hs : 10000 ≤ ℓ^2 := by
    exact le_trans (by norm_num : (10000:ℝ) ≤ 100^2) (pow_le_pow_left₀ (by norm_num) hl 2)
  have hd₂ := le_mul_of_one_le_left (sq_nonneg ℓ) hd
  have hq₂ := hs.trans (le_mul_of_one_le_left (sq_nonneg ℓ) hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left hn.le (by norm_num)
    exact (hs.trans (pow_le_pow_right₀ hℓ (by decide : 2 ≤ 10))).trans
      (le_mul_of_one_le_left (by positivity) hd)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hq₂])
  · rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left hn.le (by linarith only [hq₂])
      (mul_le_mul_of_nonneg_right hqd (sq_nonneg ℓ))
  · exact div_le_self hn.le (by linarith only [hs, hd₂])

end PaperB.Redraw93
#print axioms PaperB.Redraw93.tail_small
#print axioms PaperB.Redraw93.bad_budget
