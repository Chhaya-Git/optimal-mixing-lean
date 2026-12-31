module
public import Resolve45

@[expose] public section

/-! Numerical margins for the five-level union and the predecessor of a redraw. -/
noncomputable section
open Real
namespace Margin45

theorem margins {ℓ n : ℝ} (h : 10^36 ≤ ℓ) (hn : (exp ℓ)^6 ≤ n) :
    10^6 * exp ℓ ≤ (Size45.D ℓ:ℝ)^2 ∧
    (exp ℓ)^2 * (2*n / ℓ^10 + (1 + exp ℓ)^3) ≤ (Size45.D ℓ:ℝ)^2 * n ∧
    500 * exp ℓ * (2*n / ℓ^10 + (1 + exp ℓ)^3) ≤ (Size45.D ℓ:ℝ) * n := by
  have h1 : 1 ≤ ℓ := by linarith
  have h0 : 0 < ℓ := by linarith
  have hd := (Resolve45.constants h).1
  have hd0 := exp_pos ℓ
  have hn0 : 0 ≤ n := le_trans (by positivity) hn
  have huge := Size45.big h
  have h11 : 1 ≤ ℓ^11 := one_le_pow₀ h1
  have hD : exp ℓ / (4 * ℓ^3) ≤ (Size45.D ℓ : ℝ) := by
    have z := Nat.lt_floor_add_one (exp ℓ / (2 * ℓ^3))
    change exp ℓ / (2 * ℓ^3) < (Size45.D ℓ : ℝ) + 1 at z
    have a : exp ℓ / (2 * ℓ^3) = 2 * (exp ℓ / (4 * ℓ^3)) := by ring
    have b : (16:ℝ) ≤ Size45.D ℓ := by exact_mod_cast Size45.lower h
    linarith
  have hD2 := pow_le_pow_left₀ (by positivity) hD 2
  have edit : (1 + exp ℓ)^3 ≤ n / ℓ^10 := by
    rw [le_div_iff₀ (by positivity)]
    have h10 : ℓ^10 ≤ ℓ^11 := pow_le_pow_right₀ h1 (by decide)
    have ha : 8 * ℓ^10 ≤ (exp ℓ)^3 := by
      have hle : exp ℓ ≤ (exp ℓ)^3 := le_self_pow₀ (by linarith) (by decide)
      linarith
    calc
      _ ≤ (2 * exp ℓ)^3 * ℓ^10 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity)
      _ ≤ exp ℓ ^ 6 := by linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hd0.le 3)]
      _ ≤ n := hn
  have mass : 2*n / ℓ^10 + (1 + exp ℓ)^3 ≤ 3*n / ℓ^10 := by
    refine (add_le_add_right edit _).trans ?_
    exact le_of_eq (by ring)
  refine ⟨le_trans ?_ hD2, le_trans (mul_le_mul_of_nonneg_left mass (by positivity))
    (le_trans ?_ (mul_le_mul_of_nonneg_right hD2 hn0)),
    le_trans (mul_le_mul_of_nonneg_left mass (by positivity))
    (le_trans ?_ (mul_le_mul_of_nonneg_right hD hn0))⟩
  · have hl6 : ℓ^6 ≤ ℓ^11 := pow_le_pow_right₀ h1 (by decide)
    field_simp
    linarith
  · have hl4 : 48 ≤ ℓ^4 := by
      have := le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)
      linarith
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl4 hn0]
  · have hl7 : 6000 ≤ ℓ^7 := by
      have := le_self_pow₀ h1 (by decide : (7:ℕ) ≠ 0)
      linarith
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl7 hn0]

end Margin45
#print axioms Margin45.margins
