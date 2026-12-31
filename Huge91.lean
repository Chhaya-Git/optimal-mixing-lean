module
public import Setup91

@[expose] public section

namespace PaperB.Penalty87
open Real

/-- A finite lower bound on d for ℓ = log d. -/
theorem huge_degree {d ℓ : ℝ} (he : exp ℓ = d) (hl : 220 ≤ ℓ) :
    10000*ℓ^3 ≤ d := by
  have hl₀ : 0 < ℓ := by linarith
  have h := add_one_le_exp (ℓ/12)
  have h₁ : ℓ/12 ≤ exp (ℓ/12) := by linarith only [h]
  have h₂ : 7 ≤ exp (ℓ/12) := by linarith only [h, hl]
  have ht : 22*ℓ ≤ exp (ℓ/3) := calc
    22*ℓ ≤ ℓ/12*7^3 := by linarith only [hl]
    _ ≤ exp (ℓ/12)*exp (ℓ/12)^3 :=
      mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) h₂ 3) (by norm_num) (exp_pos _).le
    _ = exp (ℓ/3) := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  calc
    10000*ℓ^3 ≤ (22*ℓ)^3 := by linarith only [pow_pos hl₀ 3]
    _ ≤ exp (ℓ/3)^3 := pow_le_pow_left₀ (by positivity) ht 3
    _ = d := by rw [← exp_nat_mul, show (↑(3:ℕ):ℝ)*(ℓ/3) = ℓ by norm_num; ring, he]

theorem huge_cost {d ℓ : ℝ} (he : exp ℓ = d) (hl : 220 ≤ ℓ) :
    5*ℓ^2 / sqrt d ≤ ℓ := by
  have hd : 0 < d := he ▸ exp_pos _
  have hl₀ : 0 < ℓ := by linarith
  have h : 5*ℓ ≤ sqrt d := by
    apply le_sqrt_of_sq_le
    linarith only [huge_degree he hl, mul_le_mul_of_nonneg_right hl (sq_nonneg ℓ),
      sq_nonneg ℓ]
  rw [div_le_iff₀ (sqrt_pos_of_pos hd)]
  linarith only [mul_le_mul_of_nonneg_left h hl₀.le]

theorem huge_linear {d ℓ : ℝ} (he : exp ℓ = d) (hl : 220 ≤ ℓ) :
    8*ℓ ≤ d := by
  have hl₀ : 0 < ℓ := by linarith
  have hs : 1 ≤ ℓ^2 := by nlinarith only [hl]
  linarith only [huge_degree he hl, mul_le_mul_of_nonneg_left hs hl₀.le, hl₀]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.huge_degree
#print axioms PaperB.Penalty87.huge_cost
#print axioms PaperB.Penalty87.huge_linear
