module
public import Event96

@[expose] public section

namespace PaperB.Redraw93
open Real

variable {d ℓ a B M D y : ℝ} {p : ℕ}

/-- The truncation level uses one extra power of y beyond the cost
of the exceptional fraction. -/
theorem rate97_range (hl : 10^36 ≤ ℓ) (hD : 1 ≤ D)
    (hlog : log (32*D) ≤ ℓ/100) (hy : 1 ≤ y) (hy' : y ≤ ℓ) :
    0 ≤ log (32*D)+51*log y ∧ log (32*D)+51*log y ≤ ℓ/32 := by
  constructor
  · exact add_nonneg (log_nonneg (by linarith only [hD]))
      (mul_nonneg (by norm_num) (log_nonneg hy))
  have hℓ : 0 < ℓ := by linarith only [hl]
  have ht := log_le_sub_one_of_pos (show 0 < ℓ/10000 by positivity)
  rw [log_div hℓ.ne' (by norm_num)] at ht
  linarith only [hl,hlog,log_le_log (zero_lt_one.trans_le hy) hy',ht,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000)]

theorem rate97_spectral (hd : exp ℓ = d) (hl : 10^36 ≤ ℓ) (hp : 0 < p)
    (hpd : d/p ≤ 2*ℓ) (ha : 1/(2*ℓ^13) ≤ a) :
    20000*d ≤ (a/2)*(p:ℝ)^2 := by
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hd₀ : 0 < d := hd ▸ exp_pos _
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hg := MarginU50.power hl (by decide : 15 ≤ 100)
  rw [hd] at hg
  have hw : d/(2*ℓ) ≤ (p:ℝ) :=
    (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ (by positivity)).mp hpd)
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 2))
    (pow_le_pow_left₀ (by positivity) hw 2) (sq_nonneg _) (by positivity))
  field_simp
  linarith only [hg,pow_pos hℓ 15]

theorem rate97_margin (hd : exp ℓ = d) (hl : 10^36 ≤ ℓ)
    (hD : 1 ≤ D) (hy : 1 ≤ y) (ha : 1/y^50 ≤ a) :
    32*log d ≤ exp (log (32*D)+51*log y)*(a/2)*(2*(1/(y*(D/ℓ)))) := by
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hD₀ : 0 < D := by linarith only [hD]
  have hy₀ : 0 < y := by linarith only [hy]
  rw [← hd, log_exp, exp_add, exp_log (by positivity : 0 < 32*D),
    show (51:ℝ) = (51:ℕ) by norm_num, exp_nat_mul, exp_log hy₀]
  have hw : 1 ≤ a*y^50 := (div_le_iff₀ (by positivity)).mp ha
  calc
    32*ℓ ≤ 32*ℓ*(a*y^50) := le_mul_of_one_le_right (by positivity) hw
    _ = _ := by field_simp

private theorem rate97_side (hD : 1 ≤ D)
    (hcost : exp (2*(B+M+10)) ≤ D) (hy : 1 ≤ y) :
    exp (B+M+(log (32*D)+51*log y)/70) ≤ D*y/16 := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hb := log_le_log (exp_pos _) hcost
  rw [log_exp] at hb
  have h16 : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
    log_div (by positivity) (by norm_num), log_mul hD₀.ne' hy₀.ne',
    log_mul (by norm_num : (32:ℝ) ≠ 0) hD₀.ne']
  linarith only [hb, h16, log_nonneg hD, log_nonneg hy,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)]

theorem rate97_small (hd : exp ℓ = d) (hl : 10^36 ≤ ℓ) (hp : 0 < p)
    (hpd : d/p ≤ 2*ℓ) (hB : d/p ≤ ℓ-2*log ℓ+B)
    (hD : 1 ≤ D) (hcost : exp (2*(B+M+10)) ≤ D) (hy : 1 ≤ y) :
    4*(2*(1/(y*(D/ℓ)))) ≤ exp (-(d/p+M+(log (32*D)+51*log y)/70))*p := by
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hw : d/(2*ℓ) ≤ (p:ℝ) :=
    (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ (by positivity)).mp hpd)
  have hR : exp (d/p+M+(log (32*D)+51*log y)/70) ≤ d/ℓ^2*(D*y/16) := by
    have hbase : exp (ℓ-2*log ℓ) = d/ℓ^2 := by
      rw [exp_sub,hd,show (2:ℝ) = (2:ℕ) by norm_num,exp_nat_mul,exp_log hℓ]
    rw [← hbase]
    apply le_trans _ (mul_le_mul_of_nonneg_left (rate97_side hD hcost hy) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hB]
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left hR (by positivity))
  exact Eq.trans_le (by field_simp; ring) hw

end PaperB.Redraw93
#print axioms PaperB.Redraw93.rate97_range
#print axioms PaperB.Redraw93.rate97_spectral
#print axioms PaperB.Redraw93.rate97_margin
#print axioms PaperB.Redraw93.rate97_small
