module
public import ScalesD50

@[expose] public section

/-! The truncated reciprocal doubles at each level. The cost
of the increase is geometric, and the final remainder is tiny. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 ScalesD50
namespace PriceD50
set_option maxHeartbeats 1800000
variable {I : Type*} [Fintype I] {p : I → ℝ} {ℓ u : ℝ} {N : ℕ}

def limits (p : I → ℝ) (ℓ u : ℝ) (N : ℕ) :=
  ∀ j ≤ N, many p u j ≤ Fintype.card I/(r j)^10 + Fintype.card I/ℓ^16/2

lemma step (p : I → ℝ) (j : ℕ) :
    trunc p u (j+1) ≤ trunc p u j + price u j * many p u j := by
  have he : price u (j+1) = 2*price u j := by rw [price,price,ScalesD50.next]; ring
  rw [trunc,trunc,many,mass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h : price u j < p v
  · rw [ind_pos h,mul_one,min_eq_right h.le]
    exact (min_le_right _ _).trans_eq (by rw [he,two_mul])
  rw [ind_neg h,mul_zero,add_zero,min_eq_left (le_of_not_gt h)]
  exact min_le_left _ _

variable (h : schedule ℓ u N) (ht : limits p ℓ u N)
include h ht

lemma truncated (j : ℕ) (hj : j ≤ N) :
    trunc p u j ≤ (5 - 4/r j) * Fintype.card I * u := by
  induction j with
  | zero =>
    refine (sum_le_sum (g:=fun _ => u) fun v _ =>
      (min_le_right (p v) (price u 0)).trans_eq (by simp [price,r])).trans_eq ?_
    norm_num [r]
  | succ j ih =>
    have hp := h.pos
    have hj' := (Nat.le_succ j).trans hj
    have hr : 0 < r j := by linarith [one j]
    have hh := (ht j hj').trans (reserve h (Nat.cast_nonneg _) hj')
    refine (step p j).trans (le_trans
      (add_le_add (ih hj') (mul_le_mul_of_nonneg_left hh
        (show 0 ≤ price u j by unfold price; positivity))) ?_)
    rw [price,ScalesD50.next]
    exact le_of_eq (by field_simp; ring)

theorem sum (hu : ∀ v, p v ≤ 1) :
    (∑ v, p v) ≤ 6 * Fintype.card I * u := by
  have hl : 1 ≤ ℓ := by linarith [h.large]
  have hp := h.pos
  have hr : 0 < r N := by linarith [one N]
  have he : (∑ v, p v) ≤ trunc p u N + many p u N := by
    rw [trunc,many,mass,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases ha : price u N < p v
    · rw [ind_pos ha,min_eq_right ha.le]
      exact (hu v).trans (le_add_of_nonneg_left (by unfold price; positivity))
    rw [ind_neg ha,min_eq_left (le_of_not_gt ha),add_zero]
  have h1 := (ht N le_rfl).trans (last h (Nat.cast_nonneg _))
  have h2 : (Fintype.card I:ℝ)/ℓ^4 ≤ Fintype.card I * u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.ratio (Nat.cast_nonneg _))
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (le_self_pow₀ hl (by decide : 4 ≠ 0))
  have h3 : 0 ≤ 4/r N * Fintype.card I * u := by positivity
  linarith only [he,truncated h ht N le_rfl,h1,h2,h3]

end PriceD50
#print axioms PriceD50.sum
