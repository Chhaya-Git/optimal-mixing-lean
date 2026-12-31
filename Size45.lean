module
public import Failure44

@[expose] public section

open scoped Classical
noncomputable section
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)

namespace Size45

def D (ℓ : ℝ) : ℕ := ⌊exp ℓ / (2 * ℓ^3)⌋₊

def k (ℓ : ℝ) : ℕ := ⌊10 * exp ℓ / ℓ^3⌋₊

variable {ℓ : ℝ}

theorem big (hl : 10^36 ≤ ℓ) : 10^60 * ℓ^11 ≤ exp ℓ := by
  have h0 : 0 ≤ ℓ := by linarith
  have h := Real.pow_div_factorial_le_exp ℓ h0 13
  norm_num [Nat.factorial] at h
  have h2 : (10:ℝ)^72 ≤ ℓ^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^36) hl 2
    norm_num at this ⊢; linarith
  have p : 0 ≤ ℓ^11 := by positivity
  have h3 : 10^60 * ℓ^11 * 6227020800 ≤ ℓ^13 := by
    have e : ℓ^13 = ℓ^11 * ℓ^2 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h2 p]
  have h4 : 10^60 * ℓ^11 ≤ ℓ^13 / 6227020800 := by
    rw [le_div_iff₀ (by norm_num)]; exact h3
  linarith

theorem quot (hl : 10^36 ≤ ℓ) : 10^60 * ℓ^8 ≤ exp ℓ / ℓ^3 := by
  have hp : 0 < ℓ := by linarith
  rw [le_div_iff₀ (by positivity)]
  have e : 10^60 * ℓ^8 * ℓ^3 = 10^60 * ℓ^11 := by ring
  rw [e]; exact big hl

theorem pows (hl : 10^36 ≤ ℓ) : 1 ≤ ℓ^2 ∧ ℓ^2 ≤ ℓ^8 := by
  have h1 : 1 ≤ ℓ := by linarith
  exact ⟨one_le_pow₀ h1, pow_le_pow_right₀ h1 (by norm_num)⟩

theorem D_eq (ℓ : ℝ) : exp ℓ / (2 * ℓ^3) = (exp ℓ / ℓ^3) / 2 := by
  rw [mul_comm, ← div_div]

theorem lower (hl : 10^36 ≤ ℓ) : 16 ≤ D ℓ := by
  have hq := quot hl
  have hp := pows hl
  unfold D
  rw [D_eq]
  apply Nat.le_floor
  push_cast
  linarith

theorem cost (hl : 10^36 ≤ ℓ) :
    ℓ^2 + 4 + 5 * (2 * (D ℓ : ℝ)) + exp ℓ / ℓ^3 ≤ (k ℓ : ℝ) := by
  have hq := quot hl
  have hp := pows hl
  have q0 : 0 ≤ exp ℓ / ℓ^3 := by linarith [show 0 ≤ 10^60 * ℓ^8 by positivity]
  have hD : (D ℓ : ℝ) ≤ (exp ℓ / ℓ^3) / 2 := by
    unfold D; rw [D_eq]; exact Nat.floor_le (by linarith)
  have hk : 10 * (exp ℓ / ℓ^3) < (k ℓ : ℝ) + 1 := by
    unfold k; rw [mul_div_assoc]; exact Nat.lt_floor_add_one _
  linarith

theorem ceil (hl : 10^36 ≤ ℓ) : exp ℓ / (10 * ℓ^3) ≤ (⌈(D ℓ : ℝ)/4⌉₊ : ℝ) := by
  have hq := quot hl
  have hp := pows hl
  have hD : (exp ℓ / ℓ^3) / 2 < (D ℓ : ℝ) + 1 := by
    unfold D; rw [D_eq]; exact Nat.lt_floor_add_one _
  have hc := Nat.le_ceil ((D ℓ : ℝ)/4)
  have e : exp ℓ / (10 * ℓ^3) = (exp ℓ / ℓ^3) / 10 := by rw [mul_comm, ← div_div]
  rw [e]
  linarith

theorem upper (hl : 10^36 ≤ ℓ) : (k ℓ : ℝ) ≤ 10 * exp ℓ / ℓ^3 := by
  have hp : 0 < ℓ := by linarith
  unfold k
  exact Nat.floor_le (by positivity)

theorem short (hl : 10^36 ≤ ℓ) : exp (-(exp ℓ / ℓ^10)) ≤ exp (-ℓ/10^6) := by
  have hp : 0 < ℓ := by linarith
  have hb := big hl
  apply exp_le_exp.mpr
  rw [neg_div]
  apply neg_le_neg
  rw [le_div_iff₀ (by positivity)]
  have e : ℓ / 10^6 * ℓ^10 = ℓ^11 / 10^6 := by ring
  rw [e]
  have p : 0 ≤ ℓ^11 := by positivity
  have : ℓ^11 / 10^6 ≤ 10^60 * ℓ^11 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

end Size45

#print axioms Size45.lower
#print axioms Size45.cost
#print axioms Size45.ceil
#print axioms Size45.upper
#print axioms Size45.short
