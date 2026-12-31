module
public import Setup91

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Real

private lemma degree_large {d ℓ : ℝ} (hl : 220 ≤ ℓ) (hd : 10000*ℓ^3 ≤ d) :
    10000 ≤ d := by
  have h : 1 ≤ ℓ^3 := one_le_pow₀ (by linarith)
  linarith

theorem size_range {n d ℓ : ℝ} (hl : 220 ≤ ℓ) (hd : 10000*ℓ^3 ≤ d)
    (hn : d^6*ℓ ≤ n) : 4*(d+1) ≤ n := by
  have h : 1 ≤ d := by linarith [degree_large hl hd]
  have he : d ≤ d^6 := by
    simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 6)
  have hb : d*220 ≤ d^6*ℓ :=
    mul_le_mul he hl (by norm_num) (by linarith)
  linarith

/-- Bound the logarithm by scaling its argument against d⁸. The ratio
n / d⁶ dominates ℓ throughout the growing-degree range. -/
theorem overhead_range {n d q ℓ : ℝ} (hl : 220 ≤ ℓ) (hd : 10000*ℓ^3 ≤ d)
    (he : exp ℓ = d) (hq : 0 ≤ q) (hq' : q ≤ d) (hn : d^6*ℓ ≤ n) :
    1040*d^2*(1+log (2*n*d+1))*q ≤ n := by
  have hb := degree_large hl hd
  have hp : 0 < d := by linarith
  have hn1 : 1 ≤ n := by linarith [size_range hl hd hn]
  have hn0 : 0 < n := by linarith
  let r := n/d^6
  have hr : ℓ ≤ r := (le_div_iff₀ (by positivity : 0 < d^6)).mpr (by rwa [mul_comm])
  have hr0 : 0 < r := by linarith
  have hrn : d^6*r = n := mul_div_cancel₀ n (by positivity)
  have hx : 2*n*d+1 ≤ d^8*r := by
    have ht : 2*d+1 ≤ d^2 := by nlinarith only [hb]
    calc
      _ ≤ n*(2*d+1) := by linarith only [hn1]
      _ ≤ n*d^2 := mul_le_mul_of_nonneg_left ht hn0.le
      _ = d^8*r := by rw [← hrn]; ring
  have hy : 1+log (2*n*d+1) ≤ 9*r := by
    have hlog := log_le_log (by positivity : 0 < 2*n*d+1) hx
    rw [log_mul (by positivity) hr0.ne', log_pow,
      show log d = ℓ by rw [← he, log_exp]] at hlog
    norm_num at hlog
    linarith only [hlog, hr, log_le_sub_one_of_pos hr0]
  have hc : 9360 ≤ d^3 := by
    have hh : d ≤ d^3 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ d) (by decide : 1 ≤ 3)
    linarith
  calc
    _ ≤ 1040*d^2*(9*r)*d := mul_le_mul
      (mul_le_mul_of_nonneg_left hy (by positivity)) hq' hq (by positivity)
    _ = 9360 * (d^3*r) := by ring
    _ ≤ d^3 * (d^3*r) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = n := by rw [← hrn]; ring

end PaperB.Penalty87

#print axioms PaperB.Penalty87.size_range
#print axioms PaperB.Penalty87.overhead_range
