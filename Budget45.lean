module
public import Centre45

@[expose] public section

/-! The numerical budget: `e + Terminal45.price ℓ + Centre45.price ℓ A ≤ 1/4`. -/
open scoped Classical
noncomputable section
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)

namespace Budget45

theorem ok {ℓ A e : ℝ} (hl : 10^36 ≤ ℓ) (hA : 0 ≤ A) (ha : A ≤ (exp ℓ)^350)
    (he : e ≤ 1/8) : e + Terminal45.price ℓ + Centre45.price ℓ A ≤ 1/4 := by
  have hl0 : 0 < ℓ := by linarith
  have big := Size45.big hl
  have hD : (16:ℝ) ≤ Size45.D ℓ := by exact_mod_cast Size45.lower hl
  unfold Terminal45.price Centre45.price
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
  set d := exp ℓ with hd
  have d1 : 1000 ≤ d := by have := add_one_le_exp ℓ; linarith
  have d0 : 0 < d := by linarith
  -- the short tail
  have hs : exp (-ℓ / 10^6) ≤ 1/100 := by
    have h1 : 100 ≤ exp (ℓ / 10^6) := by
      have := add_one_le_exp (ℓ / 10^6)
      have : 10^30 ≤ ℓ / 10^6 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have h2 : exp (-ℓ / 10^6) * exp (ℓ / 10^6) = 1 := by
      rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
    have h3 := exp_pos (-ℓ / 10^6)
    nlinarith
  -- the doubly exponential factor
  set E := exp (-(d / ℓ^10)) with hE
  have E0 : 0 ≤ E := (exp_pos _).le
  have hEd : E * d^400 ≤ 1 := by
    have h1 : -(d / ℓ^10) + 400 * ℓ ≤ 0 := by
      have : 400 * ℓ ≤ d / ℓ^10 := by
        rw [le_div_iff₀ (by positivity)]
        have e1 : 400 * ℓ * ℓ^10 = 400 * ℓ^11 := by ring
        have := pow_pos hl0 11
        rw [e1]; nlinarith
      linarith
    have h2 : exp (400 * ℓ) = d^400 := by
      rw [show (400:ℝ) * ℓ = ((400:ℕ):ℝ) * ℓ by norm_num, exp_nat_mul]
    rw [← h2, hE, ← exp_add]
    exact exp_le_one_iff.mpr h1
  -- the geometric sums
  set r := d / (2 * (Size45.D ℓ : ℝ)) with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ d := by
    rw [hr, div_le_iff₀ (by positivity)]; nlinarith
  have r2 : r^2 ≤ d^2 := pow_le_pow_left₀ r0 r1 2
  have r3 : r^3 ≤ d^3 := pow_le_pow_left₀ r0 r1 3
  have dd2 : d^2 ≤ d^3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have dd1 : d ≤ d^3 := le_self_pow₀ (by linarith) (by norm_num)
  have hS : 1 + r + r^2 + r^3 ≤ 4 * d^3 := by linarith
  have hS0 : 0 ≤ 1 + r + r^2 + r^3 := by positivity
  have hq : 2 * d / Size45.D ℓ ≤ d := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq0 : 0 ≤ 2 * d / Size45.D ℓ := by positivity
  have hX : 1 + 2 * d / Size45.D ℓ * (1 + r + r^2 + r^3) ≤ d^5 := by
    have h1 := mul_le_mul hq hS hS0 d0.le
    have d4 : 1 ≤ d^4 := one_le_pow₀ (by linarith)
    have e1 : d^5 = d * d^4 := by ring
    have e2 : d * (4 * d^3) = 4 * d^4 := by ring
    have : 1000 * d^4 ≤ d * d^4 := mul_le_mul_of_nonneg_right d1 (by positivity)
    linarith
  have hX0 : 0 ≤ 1 + 2 * d / Size45.D ℓ * (1 + r + r^2 + r^3) := by positivity
  -- terminal term
  have hT : E * (1 + r + r^2 + r^3) ≤ 4/1000 := by
    have h1 : E * (1 + r + r^2 + r^3) ≤ E * (4 * d^3) := mul_le_mul_of_nonneg_left hS E0
    have h2 : 1000 ≤ d^397 := d1.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h3 : E * d^3 * 1000 ≤ E * d^3 * d^397 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e1 : E * d^3 * d^397 = E * d^400 := by ring
    nlinarith
  -- centre term
  have hC : 2 * A * E * (1 + 2 * d / Size45.D ℓ * (1 + r + r^2 + r^3)) ≤ 2/1000 := by
    have hAE : 0 ≤ 2 * A * E := by positivity [hA]
    have h1 : 2 * A * E * (1 + 2 * d / Size45.D ℓ * (1 + r + r^2 + r^3)) ≤
        2 * d^350 * E * d^5 :=
      (mul_le_mul_of_nonneg_left hX hAE).trans (by gcongr)
    have h2 : 1000 ≤ d^45 := d1.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h3 : d^350 * E * d^5 * 1000 ≤ d^350 * E * d^5 * d^45 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e1 : d^350 * E * d^5 * d^45 = E * d^400 := by ring
    nlinarith
  linarith

end Budget45

#print axioms Budget45.ok
