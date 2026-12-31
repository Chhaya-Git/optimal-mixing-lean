module
public import Graph54

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

/-! Controlling the weight change at a fixed exterior. The exponential
factor is evaluated at the original configuration before refreshing a block. -/

def damp (b : ℝ) := Real.exp (-(b/2))

lemma positive (b : ℝ) : 0 < damp b := exp_pos _

lemma small {b : ℝ} (hb : 0 ≤ b) : damp b ≤ 1 := by
  rw [damp,exp_le_one_iff]
  linarith

lemma compare {b t : ℝ} (ht : t ≤ b + 1) : damp b ≤ 2 * damp t := by
  have h : 1 / 2 ≤ Real.exp (-(1/2)) := by linarith [Real.add_one_le_exp (-(1/2))]
  have e : damp b * exp (-(1/2)) ≤ damp t := by
    rw [damp,damp,← exp_add,exp_le_exp]
    linarith
  linarith only [e,mul_le_mul_of_nonneg_left h (positive b).le]

lemma estimate {b : ℝ} (hb : 0 ≤ b) :
    (1 + b/4)^2 * damp b ≤ 1 := by
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ b/4+1) (Real.add_one_le_exp (b/4)) 2
  rw [add_comm, pow_two (exp _), ← exp_add] at e
  rw [damp,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  convert e using 2
  ring

lemma absorb {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (ht : w ≤ 1+M) :
    4 * b * w * damp b ≤ M * w * damp b / 2 + 512 := by
  rcases le_total (8*b) M with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hw (positive b).le)]
  have e : 4*b*w ≤ 512*(1+b/4)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (ht.trans (by linarith : 1+M ≤ 1+8*b)) hb,hb]
  have q := mul_le_mul_of_nonneg_right e (positive b).le
  by_cases hM : 0 ≤ M
  · linarith only [q, estimate hb, show 0 ≤ M*w*damp b by have := positive b; positivity]
  have g : 4*b*w - M*w/2 ≤ 512*(1+b/4)^2 := by
    nlinarith [mul_nonneg hb (show 0 ≤ 1-w by linarith),mul_le_mul_of_nonneg_right
      (show -1 ≤ M by linarith) hw]
  linarith only [mul_le_mul_of_nonneg_right g (positive b).le,estimate hb]
end Rows55
