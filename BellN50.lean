module
public import RowN50

@[expose] public section

/-! A discrete Gaussian bound for the weight of possible degrees. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace BellN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

def point (d i : ℕ) := exp (-((i:ℝ)-d)^2/d)
def q (d : ℕ) := exp (-(1/√d))

lemma geometric {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (∑ i ∈ range k, exp (-(1/d)) ^ i) ≤ d+1 := by
  let p := exp (-(1/d))
  have hp : 1/(d+1) ≤ 1-p := by
    have hd' : 0 < d := by positivity
    have h₁ : p ≤ d/(d+1) := by
      rw [show p = 1/exp (1/d) by simp [p,exp_neg],div_le_div_iff₀ (exp_pos _) (by positivity)]
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/d)) hd'.le
      rw [mul_add,mul_one,mul_one_div_cancel hd'.ne'] at he
      linarith
    linarith only [h₁,show 1/(d+1)+d/(d+1) = 1 by field_simp; ring]
  apply le_of_mul_le_mul_right _ ((by positivity : (0:ℝ) < 1/(d+1)) |>.trans_le hp)
  rw [geom_sum_mul_neg]
  refine le_trans (sub_le_self _ (by positivity)) ?_
  exact (div_le_iff₀ (by positivity : 0 < d+1)).mp hp |>.trans_eq (mul_comm _ _)

lemma flank (hd : 0 < d) {i j : ℕ} (he : ((i:ℝ)-d)^2 = (j:ℝ)^2) :
    point d i ≤ exp 1 * q d ^ j := by
  have hp : 0 < √(d:ℝ) := by positivity
  rw [point,q,← exp_nat_mul,← exp_add,exp_le_exp,he,← Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)]
  rw [Real.sqrt_sq hp.le]
  field_simp
  nlinarith [sq_nonneg ((j:ℝ)-√d)]

lemma right (hd : 0 < d) (n : ℕ) :
    ∑ i ∈ range n, point d (d+i) ≤ exp 1*(√d+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric (by positivity : 0 < √(d:ℝ)) n)
    (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun i _ => flank hd (by push_cast;ring)

lemma left (hd : 0 < d) :
    ∑ i ∈ range d, point d i ≤ exp 1*(√d+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric (by positivity : 0 < √(d:ℝ)) d)
    (exp_pos _).le)
  rw [mul_sum,← Finset.sum_range_reflect]
  refine sum_le_sum fun i hi => ?_
  have hu : d-1-i+i+1=d := by have := mem_range.mp hi; omega
  have ht : ((d-1-i:ℕ):ℝ)+i+1=d := by exact_mod_cast hu
  refine le_trans (flank hd (j:=i+1) ?_) ?_
  · push_cast
    rw [show ((d-1-i:ℕ):ℝ)-(d:ℝ) = -((i:ℝ)+1) by linarith]
    ring
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hq : q d ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact pow_le_pow_of_le_one (exp_pos _).le hq (Nat.le_succ _)

lemma sum (hd : 0 < d) (n : ℕ) :
    ∑ i ∈ range n, point d i ≤ 4*exp 1*√d := by
  have hs := sum_le_sum_of_subset_of_nonneg (f:=point d)
    (range_mono (Nat.le_add_left n d)) (fun _ _ _ => (exp_pos _).le)
  rw [sum_range_add] at hs
  have hh : 1 ≤ √(d:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  linarith only [hs,left hd,right hd n,mul_le_mul_of_nonneg_left hh (exp_pos 1).le]

end BellN50
#print axioms BellN50.sum
