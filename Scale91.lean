module
public import Setup91

@[expose] public section

namespace PaperB.Penalty87
open Real

/-- Both sides retain the exact exponent d-1 of the single-draw factor. -/
theorem scale_sandwich {d Q : ℕ} (hQ : 2 ≤ Q) (hd : Q+1 ≤ d) :
    (d:ℝ)*Real.exp (-((d:ℝ)-1)/((Q:ℝ)-1)) ≤ scaleD d Q ∧
      scaleD d Q ≤ (d:ℝ)*Real.exp (-((d:ℝ)-1)/Q) := by
  have hQ₁ : (1:ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hQ₀ : (0:ℝ) < Q := by linarith
  have hx : 0 < 1-1/(Q:ℝ) := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ₁)
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hx)
  have h₂ := log_le_sub_one_of_pos hx
  have hinv : (1-1/(Q:ℝ))⁻¹-1 = 1/((Q:ℝ)-1) := by
    have hne := sub_pos.mpr hQ₁
    field_simp
    ring
  rw [log_inv, hinv] at h₁
  have hpow : (1-1/(Q:ℝ))^(d-1) = exp (((d:ℝ)-1) * log (1-1/(Q:ℝ))) := by
    have he := exp_log (pow_pos hx (d-1))
    rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at he
    exact he.symm
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd₀ := sub_nonneg.mpr hd₁
  unfold scaleD
  rw [hpow]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    rw [neg_div, ← mul_one_div ((d:ℝ)-1)]
    linarith only [mul_le_mul_of_nonneg_left h₁ hd₀]
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    rw [neg_div, ← mul_one_div ((d:ℝ)-1)]
    linarith only [mul_le_mul_of_nonneg_left h₂ hd₀]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.scale_sandwich
