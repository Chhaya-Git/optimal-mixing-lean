module
public import SignedColumn101

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Real

/-- If the redraw more than doubles a count, the relative error is large
even when the initial count is only a very small fraction of all sites. -/
theorem doubled {r z : ℝ} (hr : 0 ≤ r) (hz : 2*r < z) : r/3 ≤ relative r z := by
  rw [relative,le_div_iff₀ (by linarith : 0 < r+z)]
  linarith only [mul_nonneg (sub_nonneg.mpr hz.le)
    (show 0 ≤ 3*z-r by linarith)]

theorem excess {r z t : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : r ≤ 4*t) (hz : 5*t < z) :
    t/9 ≤ relative r z := by
  rw [relative,le_div_iff₀ (by linarith : 0 < r+z)]
  have hh : t ≤ z-r := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hh (ht.trans hh)
  have h₂ := mul_le_mul_of_nonneg_left (show r+z ≤ 9*(z-r) by linarith) ht
  linarith only [h₁,h₂]

theorem accurate {n r z : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hr' : r ≤ n) (hz' : z ≤ n) (h : relative r z < n/200000000) :
    |r-z| ≤ n*(1/1000)/10 := by
  by_cases hp : r+z = 0
  · rw [show r-z = 0 by linarith,abs_zero]
    positivity
  have hu := (div_lt_iff₀ (lt_of_le_of_ne (add_nonneg hr hz) (Ne.symm hp))).mp h
  have he := mul_le_mul_of_nonneg_left (show r+z ≤ 2*n by linarith)
    (show 0 ≤ n/200000000 by positivity)
  nlinarith only [sq_abs (r-z), hu, he, abs_nonneg (r-z), hn]

def tolerance (n d ℓ : ℝ) := n/(d*ℓ^2)/3

theorem tol_limits {n d ℓ : ℝ} (hn : 0 ≤ n) (hd : 1 ≤ d) (hl : 10^36 ≤ ℓ) :
    tolerance n d ℓ ≤ n/200000000 ∧ tolerance n d ℓ ≤ (n*ℓ/d)/9 := by
  have hl' : 10000 ≤ ℓ := by linarith
  have hd' : 0 < d := by linarith
  have hl₀ : 0 < ℓ := by linarith
  have hv := pow_le_pow_left₀ (by norm_num) hl' 2
  have hp := le_mul_of_one_le_left (sq_nonneg ℓ) hd
  have hw : 3 ≤ ℓ^3 := by
    linarith only [hl',le_self_pow₀ (by linarith : 1 ≤ ℓ) (by decide : 3 ≠ 0)]
  constructor
  · rw [tolerance,div_div]
    exact div_le_div_of_nonneg_left hn (by norm_num) (by linarith only [hv,hp])
  rw [tolerance]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hw hn]

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.doubled
#print axioms PaperB.Redraw93.Signed101.excess
#print axioms PaperB.Redraw93.Signed101.accurate
#print axioms PaperB.Redraw93.Signed101.tol_limits
