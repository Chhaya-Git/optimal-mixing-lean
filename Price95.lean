module
public import Main94

@[expose] public section

namespace PaperB.Redraw93

/-- Union cost for the two neighbourhood tests and p single-site tests.
The former contribute at most 6400 ℓ/d and the latter at most 4 ℓ/d. -/
theorem union_price_bound {d n ℓ q m p : ℝ}
    (hd : 1 ≤ d) (hl : 1 ≤ ℓ) (hn : d^6*ℓ ≤ n)
    (hq : 1 ≤ q) (hqd : q*ℓ ≤ 2*d) (hm : 0 ≤ m) (hmn : m ≤ n)
    (hp : 0 ≤ p) (hpd : p ≤ 2*d) :
    2*(m*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) + p*(m*(d+1)/(n*ℓ/d)^2) ≤
      6404*ℓ/d := by
  have hd₀ := zero_lt_one.trans_le hd
  have hl₀ := zero_lt_one.trans_le hl
  have hq₀ := zero_lt_one.trans_le hq
  have hn₀ : 0 < n := (by positivity : 0 < d^6*ℓ).trans_le hn
  have hd₁ : d+1 ≤ 2*d := by linarith only [hd]
  have h₁ : 2*(m*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) ≤ 6400*ℓ/d := calc
    _ ≤ 2*(n*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) := by gcongr
    _ = 200*(d+1)^3*(q*ℓ)^2*ℓ^2/n := by field_simp; ring
    _ ≤ 200*(2*d)^3*(2*d)^2*ℓ^2/(d^6*ℓ) := by gcongr
    _ = 6400*ℓ/d := by field_simp; ring
  have h₂ : p*(m*(d+1)/(n*ℓ/d)^2) ≤ 4*ℓ/d := calc
    _ ≤ p*(m*(2*d)/(n*ℓ/d)^2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ hm) (sq_nonneg _)) hp
    _ ≤ (2*d)*(n*(2*d)/(n*ℓ/d)^2) := by gcongr
    _ = 4*d^4/(n*ℓ^2) := by field_simp; ring
    _ ≤ 4*d^4/((d^6*ℓ)*ℓ^2) := by gcongr
    _ = 4/d/(d*ℓ^3) := by field_simp
    _ ≤ 4/d := div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hl))
    _ ≤ 4*ℓ/d := by gcongr; linarith only [hl]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem union_price {d n ℓ q m p : ℝ}
    (hd : 1 ≤ d) (hl : 1 ≤ ℓ) (hn : d^6*ℓ ≤ n)
    (hq : 1 ≤ q) (hqd : q*ℓ ≤ 2*d) (hm : 0 ≤ m) (hmn : m ≤ n)
    (hp : 0 ≤ p) (hpd : p ≤ 2*d) (hs : 1000000*ℓ ≤ d) :
    2*(m*(d+1)^3/(n*(1/(q*ℓ^2))/10)^2) + p*(m*(d+1)/(n*ℓ/d)^2) < 1 := by
  apply lt_of_le_of_lt (union_price_bound hd hl hn hq hqd hm hmn hp hpd)
  exact (div_lt_one (zero_lt_one.trans_le hd)).mpr (by linarith only [hl,hs])

end PaperB.Redraw93
#print axioms PaperB.Redraw93.union_price_bound
#print axioms PaperB.Redraw93.union_price
