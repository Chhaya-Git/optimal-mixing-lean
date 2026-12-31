module
public import Deviate96

@[expose] public section

namespace PaperB.Redraw93
open Real
variable {d ℓ n T H : ℝ}

private theorem large_power (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (k : ℕ) (hk : k ≤ 100) : ℓ^k ≤ d := by
  have hl₀ : 0 < ℓ := by linarith
  rw [hd]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (MarginU50.power hl hk)

/-- Triangle centres and vertices with too many short neighbours,
for the final test of a specified colour. -/
theorem tolerance96_colour (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hn : 0 ≤ n) (hT : T ≤ n/(d^2*ℓ^2)) :
    T + 400*ℓ^4*(n/ℓ^16)/d ≤ n/(d*ℓ^6) := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have h₁ : 1/(d^2*ℓ^2) ≤ 1/(d*ℓ^12) := by
    field_simp
    exact large_power hl hd _ (by decide)
  have h₂ : 401/(d*ℓ^12) ≤ 1/(d*ℓ^6) := by
    field_simp
    linarith only [hl, le_self_pow₀ hl₁ (by decide : 6 ≠ 0)]
  apply (add_le_add_left hT _).trans
  calc
    _ = n * (1/(d^2*ℓ^2) + 400/(d*ℓ^12)) := by field_simp
    _ ≤ n * (1/(d*ℓ^12) + 400/(d*ℓ^12)) := by gcongr
    _ = n * (401/(d*ℓ^12)) := by ring
    _ ≤ n * (1/(d*ℓ^6)) := mul_le_mul_of_nonneg_left h₂ hn
    _ = _ := by ring

/-- The triangle and two deviation estimates fit the all-centre budget. -/
theorem tolerance96_all (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hn : 0 ≤ n) (hT : T ≤ n/(d^2*ℓ^2)) (hH : 1 ≤ H) :
    T + 400*ℓ^4*n/d + 400*d*n/(H*d/ℓ)^2 ≤ ℓ^5*n/d := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have ht : T ≤ n/d := by
    apply (le_add_of_nonneg_right (by positivity)).trans
      ((tolerance96_colour hl hd hn hT).trans ?_)
    exact div_le_div_of_nonneg_left hn hd₀
      (le_mul_of_one_le_right hd₀.le (one_le_pow₀ hl₁))
  have hdev : 400*d*n/(H*d/ℓ)^2 ≤ 400*ℓ^2*n/d := by
    calc
      _ ≤ 400*d*n/(1*d/ℓ)^2 := by gcongr
      _ = _ := by field_simp
  have hpow : 1+400*ℓ^4+400*ℓ^2 ≤ ℓ^5 := by
    rw [pow_succ]
    linarith only [one_le_pow₀ hl₁ (n:=4), pow_le_pow_right₀ hl₁ (by decide : 2 ≤ 4),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ ℓ^4 by positivity)]
  apply (add_le_add (add_le_add_left ht _) hdev).trans
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hd₀.le
  linarith only [mul_le_mul_of_nonneg_right hpow hn]

/-- The last dyadic count with the immovable sites included. -/
theorem tolerance96_grid (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ) (hn : 0 ≤ n) :
    2*n/ℓ^13 + n/(d*ℓ^10) ≤ n/(2*ℓ^2) := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have h₁ : 1/(d*ℓ^10) ≤ 1/ℓ^13 := by
    field_simp
    exact large_power hl hd _ (by decide)
  have h₂ : 3/ℓ^13 ≤ 1/(2*ℓ^2) := by
    field_simp
    linarith only [hl, le_self_pow₀ hl₁ (by decide : 11 ≠ 0)]
  calc
    _ = n * (2/ℓ^13 + 1/(d*ℓ^10)) := by ring
    _ ≤ n * (2/ℓ^13 + 1/ℓ^13) := by gcongr
    _ = n * (3/ℓ^13) := by ring
    _ ≤ n * (1/(2*ℓ^2)) := mul_le_mul_of_nonneg_left h₂ hn
    _ = _ := by ring

theorem tolerance96_short (hl : 10^36 ≤ ℓ) (hn : 0 ≤ n) :
    n/ℓ^16 ≤ n/(2*ℓ^2) := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  apply div_le_div_of_nonneg_left hn (by positivity)
  field_simp
  linarith only [hl, le_self_pow₀ hl₁ (by decide : 14 ≠ 0)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.tolerance96_colour
#print axioms PaperB.Redraw93.tolerance96_all
#print axioms PaperB.Redraw93.tolerance96_grid
#print axioms PaperB.Redraw93.tolerance96_short
