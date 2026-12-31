module
public import Read92

@[expose] public section

/-! Common exponential cost for the two lower-tail estimates in §7(b). -/
namespace PaperB.Tables92

theorem heavy_exponent {y n ℓ : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ ℓ)
    (hy : n/10000 ≤ y) :
    y*(ℓ/2-300000*ℓ/4) ≤ -6*n*ℓ := by
  linarith only [mul_le_mul_of_nonneg_right hy hl, mul_nonneg hn hl]

theorem light_exponent {y n ℓ L : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ ℓ)
    (hy : n/10000 ≤ y) (hL : 120000*ℓ ≤ L) :
    y*(L/2-4*L/4) ≤ -6*n*ℓ := by
  have hy₀ : 0 ≤ y := le_trans (by positivity) hy
  linarith only [mul_le_mul_of_nonneg_left hL hy₀, mul_le_mul_of_nonneg_right hy hl]

end PaperB.Tables92

#print axioms PaperB.Tables92.heavy_exponent
#print axioms PaperB.Tables92.light_exponent
