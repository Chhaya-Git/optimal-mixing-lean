module
public import Price95

@[expose] public section
namespace PaperB.Redraw93

/-- Keep n in the denominator. This bound also tends to zero at
each fixed sufficiently large degree as the vertex set grows. -/
theorem union_finite {d n ℓ q m p : ℝ}
    (hd : 1 ≤ d) (hl : 1 ≤ ℓ) (hn : 0 < n)
    (hq : 1 ≤ q) (hqd : q*ℓ ≤ 2*d) (hm : 0 ≤ m) (hmn : m ≤ n)
    (_hp : 0 ≤ p) (hpd : p ≤ 2*d) :
    2*(m*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) + p*(m*(d+1)/(n*ℓ/d)^2) ≤
      6404*d^5*ℓ^2/n := by
  have hd₀ := zero_lt_one.trans_le hd
  have hl₀ := zero_lt_one.trans_le hl
  have hq₀ := zero_lt_one.trans_le hq
  have hd₁ : d+1 ≤ 2*d := by linarith
  have h₁ : 2*(m*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) ≤ 6400*d^5*ℓ^2/n := calc
    _ ≤ 2*(n*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) := by gcongr
    _ = 200*(d+1)^3*(q*ℓ)^2*ℓ^2/n := by field_simp; ring
    _ ≤ 200*(2*d)^3*(2*d)^2*ℓ^2/n := by gcongr
    _ = _ := by ring
  have h₂ : p*(m*(d+1)/(n*ℓ/d)^2) ≤ 4*d^5*ℓ^2/n := calc
    _ ≤ 2*d*(n*(2*d)/(n*ℓ/d)^2) := by gcongr
    _ = 4*d^4/ℓ^2/n := by field_simp; norm_num
    _ ≤ 4*d^4/n := by
      gcongr
      exact div_le_self (by positivity) (one_le_pow₀ hl)
    _ ≤ 4*d^5/n := by gcongr; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)) hn.le
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem frac_lt {d n ℓ : ℝ} (hd : 1 ≤ d) (hl : 1 ≤ ℓ)
    (hn : d^6*ℓ ≤ n) (hs : 1000000*ℓ ≤ d) :
    6404*d^5*ℓ^2/n < 1 := by
  have hd' : 0 < d := by linarith
  have hl' : 0 < ℓ := by linarith
  rw [div_lt_one ((by positivity : 0 < d^6*ℓ).trans_le hn)]
  linarith only [mul_lt_mul_of_pos_left (by linarith : 6404*ℓ < d)
    (by positivity : 0 < d^5*ℓ),hn]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.union_finite
#print axioms PaperB.Redraw93.frac_lt
