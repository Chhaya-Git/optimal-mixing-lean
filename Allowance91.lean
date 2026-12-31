module
public import Setup91

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Real

/-- The two terms pay for exceptional sites and a small set of moves. -/
def allowance (n d q ℓ : ℝ) := n/(d*ℓ^10) + n/(q*ℓ^2)

variable {n d q ℓ : ℝ}

theorem allowance_nonneg (hn : 0 ≤ n) (hq : 1 ≤ q) (hd : q ≤ d) (hl : 220 ≤ ℓ) :
    0 ≤ allowance n d q ℓ := by
  have : 0 < d := by linarith
  unfold allowance
  positivity

theorem allowance_cost (hn : 0 ≤ n) (hq : 1 ≤ q) (hd : q ≤ d) (hl : 220 ≤ ℓ) :
    110*ℓ*allowance n d q ℓ*q ≤ n := by
  have hp : 0 < ℓ := by linarith
  have hq' : 0 < q := by linarith
  have he : q*ℓ^2 ≤ d*ℓ^10 :=
    mul_le_mul hd (pow_le_pow_right₀ (by linarith : 1 ≤ ℓ) (by decide : 2 ≤ 10))
      (sq_nonneg _) (hq'.le.trans hd)
  have hb : allowance n d q ℓ ≤ 2*(n/(q*ℓ^2)) := by
    unfold allowance
    rw [two_mul]
    exact add_le_add_left (div_le_div_of_nonneg_left hn (by positivity) he) _
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 110*ℓ)) hq'.le).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl hn]

theorem allowance_size (hn : 0 ≤ n) (hq : 1 ≤ q) (hd : q ≤ d) (hl : 220 ≤ ℓ) :
    20*allowance n d q ℓ ≤ n := by
  have hp : 0 ≤ allowance n d q ℓ := allowance_nonneg hn hq hd hl
  calc
    _ ≤ 110*ℓ*allowance n d q ℓ :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    _ ≤ 110*ℓ*allowance n d q ℓ*q :=
      le_mul_of_one_le_right (by positivity) hq
    _ ≤ n := allowance_cost hn hq hd hl

theorem small_exp91 (hq : 1 ≤ q) (hd : q ≤ d) (he : exp ℓ = d) (hl : 10 ≤ d) :
    30*q*exp (-(3*ℓ)) ≤ 1 := by
  have hp : 0 < d := by linarith
  rw [exp_neg, show 3*ℓ = ℓ + ℓ + ℓ by ring, exp_add, exp_add, he,
    ← div_eq_mul_inv, div_le_one (by positivity)]
  have hs : 30 ≤ d*d := by nlinarith only [hl]
  exact (mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ q)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

end PaperB.Penalty87

#print axioms PaperB.Penalty87.allowance_nonneg
#print axioms PaperB.Penalty87.allowance_cost
#print axioms PaperB.Penalty87.allowance_size
#print axioms PaperB.Penalty87.small_exp91
