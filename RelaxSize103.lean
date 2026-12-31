module
public import Size45

@[expose] public section

/-! Scalar bounds for twelve omitted directions in the recursive test.
The initial test on S still uses Size45.cost. -/
noncomputable section
namespace RelaxSize103
open Real Size45
variable {ℓ : ℝ}

theorem lower (hl : 10^36 ≤ ℓ) : 48 ≤ D ℓ := by
  have hq := quot hl
  obtain ⟨h₁,h₂⟩ := pows hl
  unfold D
  rw [D_eq]
  apply Nat.le_floor
  push_cast
  linarith only [h₁,h₂,hq]

theorem cost (hl : 10^36 ≤ ℓ) :
    ℓ^2 + 12 + 5 * (2 * (D ℓ : ℝ)) + exp ℓ / ℓ^3 ≤ (k ℓ : ℝ) := by
  have hq := quot hl
  obtain ⟨h₁,h₂⟩ := pows hl
  have hD : (D ℓ : ℝ) ≤ (exp ℓ / ℓ^3) / 2 := by
    unfold D
    rw [D_eq]
    exact Nat.floor_le (by linarith only [hq,h₁,h₂])
  have hk : 10 * (exp ℓ / ℓ^3) < (k ℓ : ℝ) + 1 := by
    unfold k
    rw [mul_div_assoc]
    exact Nat.lt_floor_add_one _
  linarith only [h₁,h₂,hq,hD,hk]

theorem coverage {a : ℝ} (hl : 10^36 ≤ ℓ) (ha : a ≤ 12) :
    a ≤ (D ℓ : ℝ)/4 := by
  have hd : (48:ℝ) ≤ D ℓ := by exact_mod_cast RelaxSize103.lower hl
  linarith only [ha,hd]

end RelaxSize103
#print axioms RelaxSize103.lower
#print axioms RelaxSize103.cost
#print axioms RelaxSize103.coverage
