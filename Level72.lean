module
public import Price72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


def level (ℓ A : ℝ) := ℓ-2*Real.log ℓ+A^2
namespace Giant
variable (h : Giant A ℓ)
include h
lemma logs : 10^24 ≤ Real.log ℓ :=
  (h.big.trans (le_self_pow₀ h.major (by decide : 100 ≠ 0))).trans h.log
lemma small : 4*Real.log ℓ ≤ ℓ := by
  have he := Real.add_one_le_exp (Real.log ℓ/2)
  have hv := pow_le_pow_left₀ (by linarith only [h.logs]) he 2
  rw [sq,sq,←exp_add,add_halves,Real.exp_log h.pos] at hv
  nlinarith only [hv,h.logs]
lemma lo : ℓ/2 ≤ level ℓ A := by
  unfold level
  linarith only [h.small,sq_nonneg A]
lemma hi : level ℓ A ≤ ℓ := by
  unfold level
  linarith only [h.log,h.mg (by decide : 2 ≤ 100),h.logs]

lemma lower : 10^6*ℓ ≤ exp ℓ*unitCost (level ℓ A) (A/ℓ) := by
  have hx := Real.add_one_le_exp ((10:ℝ)^6)
  have hp := Real.exp_log h.pos
  have he := mul_le_mul hx hp.symm.le h.pos.le (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right
    (show (10:ℝ)^6 ≤ (10:ℝ)^6+1 by norm_num) h.pos.le).trans (he.trans ?_)
  unfold unitCost
  rw [←exp_add,←exp_add,exp_le_exp]
  have hu := mul_nonneg (show 0 ≤ A/ℓ by have := h.apos;have := h.pos;positivity)
    ((show 0 ≤ ℓ/2 by linarith only [h.pos]).trans h.lo)
  unfold level at *
  linarith only [hu,h.log,h.mg (by decide : 2 ≤ 99),
    h.strong (by decide : 99 < 100),one_le_pow₀ (n:=99) h.major]

lemma upper : 200*A*(exp ℓ*unitCost (level ℓ A) (A/ℓ)) ≤ ℓ^2 := by
  have hl := h.pos
  have hu : A/ℓ * level ℓ A ≤ A := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    exact mul_le_mul_of_nonneg_left h.hi h.apos.le
  refine (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp (200*A))) (show 0 ≤ exp ℓ*unitCost (level ℓ A) (A/ℓ)
      by unfold unitCost; positivity)).trans ?_
  unfold unitCost
  rw [←exp_add,←exp_add]
  have hr : ℓ^2 = exp (2*Real.log ℓ) := by rw [two_mul,exp_add,exp_log hl,sq]
  rw [hr,exp_le_exp]
  unfold level at *
  linarith only [hu,h.strong (by decide : 1 < 2),h.big]
#print axioms lower
#print axioms upper
end Giant

end Explicit72
