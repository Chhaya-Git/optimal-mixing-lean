module
public import Profile92

@[expose] public section

namespace PaperB.Tables92
open Real

/-- The threshold for the second test absorbs the union cost. -/
theorem price93 {ℓ K f : ℝ} (hl : 0 < ℓ) (hf : 0 < f)
    (h : K+1+log (120000*128/f) ≤ log ℓ) :
    120000*ℓ ≤ threshold K f ℓ := by
  have he := exp_le_exp.mpr
    (show log (120000*128/f) ≤ -K-1+log ℓ by linarith only [h])
  rw [exp_log (by positivity), exp_add, exp_log hl, div_le_iff₀ hf] at he
  unfold threshold
  linarith only [mul_le_mul_of_nonneg_right he hl.le]

/-- Even after excluding the source colour, enough flexible mass remains. -/
theorem room93 {ℓ r K f : ℝ} (hl : 0 < ℓ) (hr : r ≤ ℓ) (hk : K ≤ ℓ)
    (hf : 0 < f) (h : 128 ≤ ℓ*f) :
    8*(r+K) ≤ exp ℓ*f := by
  have he : ℓ/2 ≤ exp (ℓ/2) := by linarith only [add_one_le_exp (ℓ/2)]
  have hs := mul_self_le_mul_self (by positivity) he
  rw [← exp_add, add_halves] at hs
  linarith only [hr, hk, hl, mul_le_mul_of_nonneg_left h hl.le,
    mul_le_mul_of_nonneg_right hs hf.le]

end PaperB.Tables92
#print axioms PaperB.Tables92.price93
#print axioms PaperB.Tables92.room93
