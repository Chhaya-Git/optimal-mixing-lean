module
public import LaplaceT50

@[expose] public section

/-! A lower-tail estimate from the read-two exponential moment. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace TailT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50 MissT50 LaplaceT50

variable {l : List E} {A : Finset I} {S : I → Finset E} {w : I → ℝ}
  {B : Bits E → Prop} {z : ℝ}

lemma point (hb : ∀ t, B t → (∑ i ∈ A, w i * ind (miss (S i) t)) ≤ z) (t : Bits E) :
    exp (-z/2) * ind (B t) ≤ ∏ i ∈ A, factor (w i) (S i) t := by
  by_cases h : B t
  · rw [ind_pos h,mul_one]
    unfold factor
    rw [← Real.exp_sum,Real.exp_le_exp]
    have he := mul_le_mul_of_nonpos_left (hb t h) (by norm_num : (-1/2:ℝ) ≤ 0)
    rw [mul_sum] at he
    convert he using 1
    · ring
    exact sum_congr rfl fun i _ => by ring
  rw [ind_neg h,mul_zero]
  exact prod_nonneg fun _ _ => (exp_pos _).le

theorem tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : l.Nodup) (h : Sparse A l S)
    (hS : ∀ i ∈ A, ∀ e ∈ S i, e ∈ l) (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1)
    (hz : 4*z ≤ ∑ i ∈ A, w i * (1-p)^(S i).card)
    (hb : ∀ t, B t → (∑ i ∈ A, w i * ind (miss (S i) t)) ≤ z) (s : Bits E) :
    mean p l (fun t => ind (B t)) s ≤ exp (-z/2) := by
  have he := mono hp hp' (point hb) l s
  rw [mul] at he
  apply le_of_mul_le_mul_left _ (exp_pos (-z/2))
  refine he.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (moment hp hp' hd h hS hw s).trans ?_
  rw [← exp_add,pow_two,← exp_add,exp_le_exp]
  linarith only [hz]

end TailT50
#print axioms TailT50.tail
