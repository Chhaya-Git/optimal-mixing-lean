module
public import MeanO50

@[expose] public section

/-! An exponential moment for the event of a short list after independent draws. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace TailO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

open DrawO50 MeanO50

def rate (d q k : ℕ) (s : ℝ) := (1-exp (-s))*mean d q - s*k

def short (k : ℕ) (r : I → C) := (vacant r).card ≤ k

variable {p : C → ℝ}

omit [Fintype V] in
theorem laplace (h : Law p) (hq : 0 < Fintype.card C) (hs : 0 ≤ s) :
    E p (fun r : I → C => exp (-s*(vacant r).card)) ≤
      exp (-(1-exp (-s))*mean (Fintype.card I) (Fintype.card C)) := by
  have he := LaplaceO50.bound (I:=I) h hs univ
  unfold E at *
  simp only [MeanO50.test] at he
  exact he.trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (lower h hq _)
    (neg_nonpos.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs))))))

theorem exponential (h : Law p) (hq : 0 < Fintype.card C) (hs : 0 ≤ s) (k : ℕ) :
    E p (fun r : I → C => exp (rate (Fintype.card I) (Fintype.card C) k s * ind (short k r))) ≤
      2 := by
  let a := rate (Fintype.card I) (Fintype.card C) k s
  have he (r : I → C) :
      exp (a*ind (short k r)) ≤ 1 + exp (a+s*k)*exp (-s*(vacant r).card) := by
    by_cases hr : short k r
    · rw [ind_pos hr,mul_one,← exp_add]
      exact le_add_of_nonneg_of_le zero_le_one (exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (show (vacant r).card ≤ k from hr) : ((vacant r).card:ℝ) ≤ k) hs]))
    rw [ind_neg hr,mul_zero,exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (he r) (positive h r)) ?_
  simp only [mul_add,sum_add_distrib]
  have ht := DrawO50.total h I
  unfold E at ht
  rw [ht]
  simp_rw [mul_left_comm (weight p _) (exp (a+s*k)),← mul_sum]
  have hu := mul_le_mul_of_nonneg_left (laplace (I:=I) h hq hs) (exp_pos (a+s*k)).le
  rw [← exp_add,show a+s*k + -(1-exp (-s))*mean (Fintype.card I) (Fintype.card C)=0 by
    unfold a rate; ring,exp_zero] at hu
  exact (add_le_add_right hu 1).trans_eq (by norm_num)

end TailO50
#print axioms TailO50.exponential
