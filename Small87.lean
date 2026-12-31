module
public import FiniteRow87

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Real

/-- Uniform strength of the flexible-mass term when the large-label
threshold is d/Q + h. -/
def strength (d Q : ℕ) (h : ℝ) := scaleD d Q * (h / ((d:ℝ)/Q+h)) / 2

/-- For a retained probability x, the chance of its absence in d-1
draws is within a factor exp(4h/3) of the uniform reference. -/
theorem absence_lower {d Q : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d)
    {h x : ℝ} (hh : 0 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hx : d*x ≤ (d:ℝ)/Q+h) :
    (1-1/(Q:ℝ))^(d-1) ≤ exp (4*h/3) * (1-x)^(d-1) := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hv : 0 < 1-1/(Q:ℝ) := sub_pos.mpr ((div_lt_one hq0).mpr (by linarith))
  have hx' : x ≤ 1/4 := le_of_mul_le_mul_left
    ((hx.trans hcut).trans_eq (by ring)) hd0
  have hb : 0 < 1-x := by linarith
  have hratio := log_le_sub_one_of_pos (div_pos hv hb)
  rw [log_div hv.ne' hb.ne'] at hratio
  have herr : (1-1/(Q:ℝ))/(1-x)-1 ≤ 4*h/(3*d) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hb]
    have hh' : 0 ≤ 4*h/(3*d) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (show 3/4 ≤ 1-x by linarith) hh'
    have h2 : 4*h/(3*d)*(3/4) = h/d := by field_simp
    have h3 : x ≤ 1/(Q:ℝ)+h/d := by
      apply le_of_mul_le_mul_left _ hd0
      rw [mul_add, mul_one_div, mul_div_cancel₀ _ hd0.ne']
      exact hx
    linarith only [h1,h2,h3]
  have hd' : (↑(d-1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hmul := mul_le_mul (hratio.trans herr) hd' (Nat.cast_nonneg (α:=ℝ) _)
    (show 0 ≤ 4*h/(3*d) by positivity)
  have he : 4*h/(3*d)*d = 4*h/3 := by field_simp
  apply (log_le_log_iff (pow_pos hv _) (mul_pos (exp_pos _) (pow_pos hb _))).mp
  rw [log_mul (exp_pos _).ne' (pow_pos hb _).ne', log_exp, log_pow, log_pow]
  linarith only [hmul,he]

theorem pay_small {d Q : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d)
    {h x : ℝ} (hh : 4 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hwin : h*exp (4*h/3) ≤ (d:ℝ)/Q+h) (hx : d*x ≤ (d:ℝ)/Q+h) :
    strength d Q h ≤ (1-exp (-1)) * d * (1-x)^(d-1) := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hh0 : 0 < h := by linarith
  have hA : 0 < (d:ℝ)/Q+h := by positivity
  have hl : h/((d:ℝ)/Q+h) * exp (4*h/3) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hA]
    exact hwin
  have ha := absence_lower hQ hd hh0.le hcut hx
  have hv : 0 ≤ 1-1/(Q:ℝ) := sub_nonneg.mpr ((div_le_one hq0).mpr (by linarith))
  have hb : 0 ≤ 1-x := by
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ hd0
    linarith only [hx,hcut,hd0]
  have he : 1/2 ≤ 1 - exp (-1) := by
    rw [exp_neg]
    have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h2)
    rw [one_div (exp 1)] at this
    linarith only [this]
  have h1 := mul_le_mul_of_nonneg_left ha (div_nonneg hh0.le hA.le)
  rw [← mul_assoc] at h1
  have h2 := h1.trans (mul_le_of_le_one_left (pow_nonneg hb _) hl)
  unfold strength scaleD
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he hd0.le) (pow_nonneg hb _))
  linarith only [mul_le_mul_of_nonneg_left h2 hd0.le]
end PaperB.Penalty87
#print axioms PaperB.Penalty87.pay_small
