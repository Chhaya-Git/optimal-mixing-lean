module
public import First114

@[expose] public section

/-! The one-colouring rate, with a quadratic penalty for class imbalance.
The two entropy estimates use the ordinary letter frequencies, avoiding
the introduction of a tilted distribution in the one-colour argument. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → ℝ} {P : Fin q → (Fin d → Fin q) → ℝ}

namespace OneProfile114
variable (D : OneProfile114 x P)
include D

theorem vertex : entropy x ≤ log (q:ℝ) := by
  simpa using gibbs D.centre (r:=fun _ => 1) (fun _ => zero_le_one) (fun _ _ => zero_lt_one)

theorem single_sum : (∑ a, x a * entropy (freq (P a))) ≤
    entropy x + ∑ a, x a * log (1-x a) := by
  have h (a : Fin q) : x a * (entropy (freq (P a)) + ∑ b, freq (P a) b * log (x b)) ≤
      x a * log (1-x a) := by
    rcases (D.centre.nn a).eq_or_lt with ha|ha
    · rw [←ha,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (D.single ha).2 ha.le
  have H := sum_le_sum (s:=univ) fun a _ => h a
  simp only [mul_add,sum_add_distrib,D.cross] at H
  linarith only [H]

theorem word_sum :
    (∑ a, x a * entropy (P a)) - (d:ℝ)*(∑ a, x a * entropy (freq (P a))) ≤
      log (Draw84.p d (q-1)) := by
  have h (a : Fin q) :
      x a * entropy (P a) - (d:ℝ)*(x a * entropy (freq (P a))) ≤
      x a * log (Draw84.p d (q-1)) := by
    rcases (D.centre.nn a).eq_or_lt with ha|ha
    · simp [←ha]
    linarith only [mul_le_mul_of_nonneg_left (D.word ha) ha.le]
  have H := sum_le_sum (s:=univ) fun a _ => h a
  rw [sum_sub_distrib,←mul_sum,←sum_mul,D.centre.total,one_mul] at H
  exact H

theorem raw : onePhi114 x P ≤
    entropy x + (d:ℝ)/2*(∑ a, x a * log (1-x a)) + log (Draw84.p d (q-1)) := by
  unfold onePhi114
  linarith only [D.word_sum,mul_le_mul_of_nonneg_left D.single_sum (Nat.cast_nonneg (α:=ℝ) d)]

theorem qp : 0 < (q:ℝ) := by
  have := D.large
  exact Nat.cast_pos.mpr (by omega)

theorem room : 0 < 1-1/(q:ℝ) := by
  have hq : (3:ℝ) ≤ q := by exact_mod_cast D.large
  exact sub_pos.mpr ((div_lt_iff₀ D.qp).mpr (by linarith only [hq]))

theorem penalty :
    (∑ a, x a * log (1-x a)) ≤ log (1-1/(q:ℝ)) -
      (∑ a, (x a-1/(q:ℝ))^2)/(1-1/(q:ℝ)) := by
  let u := 1/(q:ℝ)
  have hu : 0 < 1-u := D.room
  have h (a : Fin q) : (1-u)*(x a * log (1-x a) - x a * log (1-u)) ≤
      x a * (u-x a) := by
    rcases (D.centre.nn a).eq_or_lt with ha|ha
    · simp [←ha]
    have he := (D.single ha).1
    have hg := log_le_sub_one_of_pos (div_pos he hu)
    rw [log_div he.ne' hu.ne'] at hg
    have hc := mul_le_mul_of_nonneg_left hg hu.le
    rw [mul_sub (1-u) ((1-x a)/(1-u)),mul_div_cancel₀ _ hu.ne'] at hc
    linarith only [mul_le_mul_of_nonneg_left hc ha.le]
  have H := sum_le_sum (s:=univ) fun a _ => h a
  rw [←mul_sum,sum_sub_distrib,←sum_mul,D.centre.total,one_mul] at H
  have hs : ∑ a, x a*(u-x a) = -∑ a, (x a-u)^2 := by
    have he (a : Fin q) : x a*(u-x a) = -(x a-u)^2 + u*u - x a*u := by ring
    simp only [he,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,←sum_mul,D.centre.total,←mul_assoc]
    rw [show (q:ℝ)*u = 1 from mul_div_cancel₀ _ D.qp.ne']
    ring
  rw [hs] at H
  rw [le_sub_comm,div_le_iff₀ hu]
  linarith only [H]

theorem quadratic :
    onePhi114 x P - Draw84.rate d q ≤
      -((d:ℝ)/(2*(1-1/(q:ℝ)))) * ∑ a, (x a-1/(q:ℝ))^2 := by
  rw [Draw84.rate]
  have he := mul_le_mul_of_nonneg_left D.penalty (show 0 ≤ (d:ℝ)/2 by positivity)
  rw [mul_sub,show (d:ℝ)/2*((∑ a, (x a-1/(q:ℝ))^2)/(1-1/(q:ℝ))) =
    (d:ℝ)/(2*(1-1/(q:ℝ)))*(∑ a, (x a-1/(q:ℝ))^2) by rw [div_mul_eq_mul_div,←div_div]; ring] at he
  linarith only [D.raw,D.vertex,he]

theorem upper : onePhi114 x P ≤ Draw84.rate d q := by
  have hh := D.room
  apply sub_nonpos.mp
  exact D.quadratic.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (sum_nonneg (fun _ _ => sq_nonneg _)))

end OneProfile114
end PaperB.Overlap107
#print axioms PaperB.Overlap107.OneProfile114.single_sum
#print axioms PaperB.Overlap107.OneProfile114.word_sum
#print axioms PaperB.Overlap107.OneProfile114.raw
#print axioms PaperB.Overlap107.OneProfile114.penalty
#print axioms PaperB.Overlap107.OneProfile114.quadratic
#print axioms PaperB.Overlap107.OneProfile114.upper
