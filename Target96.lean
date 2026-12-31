module
public import Joint95

@[expose] public section

namespace PaperB.Redraw93
open Real

/-- The lower tail has the same tolerance as the empirical test. -/
theorem target96_tail {ℓ u : ℝ} (hl : 0 < ℓ) (hu : 80*log ℓ ≤ u) :
    exp (-(u/4)) ≤ 1/ℓ^20 := by
  calc
    _ ≤ exp (-(↑(20:ℕ)*log ℓ)) :=
      exp_le_exp.mpr (by norm_num; linarith only [hu])
    _ = _ := by rw [exp_neg, exp_nat_mul, exp_log hl, one_div]

private theorem target96_cost {d ℓ : ℝ} (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ) :
    1/(d*ℓ^10) ≤ 1/ℓ^20 ∧ ℓ^5/d ≤ 1/ℓ^20 := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have hpow (k : ℕ) (hk : k ≤ 100) : ℓ^k ≤ d := by
    rw [hd]
    exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (MarginU50.power hl hk)
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    exact (hpow 20 (by decide)).trans (le_mul_of_one_le_right hd₀.le (one_le_pow₀ hl₁))
  · rw [div_le_div_iff₀ hd₀ (by positivity), ← pow_add, one_mul]
    exact hpow _ (by decide)

/-- Combined error for the final list-size estimate. -/
theorem target96_all {d ℓ n u : ℝ} (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hn : 0 ≤ n) (hu : 80*log ℓ ≤ u) :
    n/(d*ℓ^10) + ℓ^5*n/d + n/ℓ^20 + n*exp (-(u/4)) ≤ n/ℓ^16 := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  obtain ⟨h₁,h₂⟩ := target96_cost hl hd
  have h₃ : 4/ℓ^20 ≤ 1/ℓ^16 := by
    field_simp
    linarith only [hl, le_self_pow₀ hl₁ (by decide : 4 ≠ 0)]
  have h : 1/(d*ℓ^10) + ℓ^5/d + 1/ℓ^20 + exp (-(u/4)) ≤ 1/ℓ^16 := by
    rw [show (4:ℝ)/ℓ^20 = 4*(1/ℓ^20) by ring] at h₃
    linarith only [h₁,h₂,h₃,target96_tail hl₀ hu]
  convert mul_le_mul_of_nonneg_left h hn using 1 <;> ring

/-- Combined error for the users of one specified colour. -/
theorem target96_colour {d ℓ n u : ℝ} (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hn : 0 ≤ n) (hu : 80*log ℓ ≤ u) :
    n/(d*ℓ^10) + n/(d*ℓ^6) + n/(d*ℓ^5) + (4*n*ℓ/d)*exp (-(u/4)) ≤
      n/(d*ℓ^4) := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have h₁ : 1/ℓ^10 ≤ 1/ℓ^5 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl₁ (by decide))
  have h₂ : 1/ℓ^6 ≤ 1/ℓ^5 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl₁ (by decide))
  have h₃ : 4*ℓ*exp (-(u/4)) ≤ 1/ℓ^5 := by
    apply (mul_le_mul_of_nonneg_left (target96_tail hl₀ hu) (by positivity : 0 ≤ 4*ℓ)).trans
    field_simp
    linarith only [hl, le_self_pow₀ hl₁ (by decide : 14 ≠ 0)]
  have h₄ : 4*(1/ℓ^5) ≤ 1/ℓ^4 := by field_simp; linarith only [hl]
  have h : 1/ℓ^10 + 1/ℓ^6 + 1/ℓ^5 + 4*ℓ*exp (-(u/4)) ≤ 1/ℓ^4 := by
    linarith only [h₁,h₂,h₃,h₄]
  convert mul_le_mul_of_nonneg_left h (div_nonneg hn hd₀.le) using 1 <;> ring

/-- The exceptional set and tolerance fit even at the last grid scale. -/
theorem target96_grid {d ℓ n u a : ℝ} (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hn : 0 ≤ n) (hu : 80*log ℓ ≤ u) (ha : 1/(2*ℓ^13) ≤ a) :
    n/(d*ℓ^10) + a*n + n/ℓ^20 + n*exp (-(u/4)) ≤ 2*a*n := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have h₁ : 3*(1/ℓ^20) ≤ 1/(2*ℓ^13) := by
    field_simp
    linarith only [hl, le_self_pow₀ hl₁ (by decide : 7 ≠ 0)]
  have h : 1/(d*ℓ^10) + a + 1/ℓ^20 + exp (-(u/4)) ≤ 2*a := by
    linarith only [h₁,ha,(target96_cost hl hd).1,target96_tail hl₀ hu]
  convert mul_le_mul_of_nonneg_left h hn using 1 <;> ring

end PaperB.Redraw93
#print axioms PaperB.Redraw93.target96_tail
#print axioms PaperB.Redraw93.target96_all
#print axioms PaperB.Redraw93.target96_colour
#print axioms PaperB.Redraw93.target96_grid
