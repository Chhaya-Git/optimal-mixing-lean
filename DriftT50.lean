module
public import TangentT50

@[expose] public section

/-! Summing the two tangent bounds gives a sufficient condition
on logarithmic weights for the joint lower-tail estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace DriftT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open TangentT50 BitsT50 LaplaceT50 MissT50
variable {A : ℝ} {T : Finset I} {α β : I → ℝ} {S : I → Finset E} {l : List E}

def budget (T : Finset I) (A R : ℝ) (α β : I → ℝ) :=
  (∑ i ∈ T, (α i + β i)) + A/(R-2*A-2)*(∑ i ∈ T, β i) ≤ R * T.card

lemma drift (ha : 0 ≤ A) (hR : 2*A+2 < R)
    (h : budget T A R α β) (hα : ∀ i ∈ T, 0 ≤ α i) (hβ : ∀ i ∈ T, 0 ≤ β i) :
    exp (A-R)*T.card ≤ ∑ i ∈ T, weight A (α i)*exp (-β i) := by
  apply le_of_mul_le_mul_left _ (exp_pos (R-A))
  rw [← mul_assoc,← exp_add,sub_add_sub_cancel,sub_self,exp_zero,one_mul]
  have ht := sum_le_sum (s:=T) fun i hi => tangent (hα i hi) ha (hβ i hi) hR
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  unfold budget at h
  linarith only [ht,h]

theorem tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : l.Nodup) (hs : Sparse T l S)
    (hS : ∀ i ∈ T, ∀ e ∈ S i, e ∈ l) (ha : 0 ≤ A) (hR : 2*A+2 < R)
    (h : budget T A R α β) (hα : ∀ i ∈ T, 0 ≤ α i) (hβ : ∀ i ∈ T, 0 ≤ β i)
    (he : ∀ i ∈ T, exp (-β i) ≤ (1-p)^(S i).card)
    {B : Bits E → Prop} {z : ℝ}
    (hz : 4*z ≤ exp (-R)*T.card)
    (hb : ∀ t, B t → (∑ i ∈ T, exp (-α i) * ind (miss (S i) t)) ≤ z)
    (s : Bits E) :
    mean p l (fun t => ind (B t)) s ≤ exp (-(exp A * z)/2) := by
  refine TailT50.tail hp hp' hd hs hS (w:=fun i => weight A (α i)) (fun _ _ => range _ _) ?_ ?_ s
  · have hu := mul_le_mul_of_nonneg_left hz (exp_pos A).le
    rw [← mul_assoc (exp A) (exp _),← exp_add,← sub_eq_add_neg] at hu
    have ht := hu.trans (drift ha hR h hα hβ)
    rw [mul_left_comm]
    exact ht.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (range _ _).1)
  intro t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb t ht) (exp_pos A).le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← exp_add,← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (ind_nonneg _)

end DriftT50
#print axioms DriftT50.drift
#print axioms DriftT50.tail
