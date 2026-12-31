module
public import LaplaceO50

@[expose] public section

/-! Uniform lower bound on the mean number of absent colours, valid for every law of one draw. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace MeanO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}
open DrawO50 AvoidO50 EmptyO50
variable {q : ℕ} {p : C → ℝ}

def mean (d q : ℕ) := (q:ℝ)*(1-1/(q:ℝ))^d

def vacant (r : I → C) := univ.filter fun i => noneAt i univ r

lemma test (s : ℝ) (r : I → C) :
    LaplaceO50.test s univ r = exp (-s*(vacant r).card) := by
  rw [mul_comm,exp_nat_mul,LaplaceO50.test,← prod_const]
  simp only [vacant,prod_filter,penalty]

lemma lower (h : Law p) (hq : 0 < Fintype.card C) (d : ℕ) :
    mean d (Fintype.card C) ≤ ∑ i, (1-p i)^d := by
  cases d with
  | zero => simp [mean]
  | succ d =>
    have he := pow_sum_div_card_le_sum_pow (s:=univ) (f:=fun i => 1-p i)
      (fun i _ => sub_nonneg.mpr (EmptyO50.le_one h i)) d
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,h.total] at he
    refine le_trans (le_of_eq ?_) he
    have hp : 0 < (Fintype.card C:ℝ) := by positivity
    rw [mean,show 1-1/(Fintype.card C:ℝ) = ((Fintype.card C:ℝ)-1)/Fintype.card C by field_simp,
      div_pow,pow_succ (Fintype.card C:ℝ)]
    field_simp

lemma exponential (hq : 1 < q) (d : ℕ) :
    (q:ℝ)*exp (-(d:ℝ)/((q:ℝ)-1)) ≤ mean d q := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast hq
  have hu : 0 < (q:ℝ)-1 := by linarith
  have hv : 0 < (q:ℝ) := by linarith
  have he : exp (-(1/((q:ℝ)-1))) ≤ 1-1/(q:ℝ) := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm _ (exp _)]
    have hs := mul_le_mul_of_nonneg_right (add_one_le_exp (1/((q:ℝ)-1)))
      (sub_nonneg.mpr ((div_le_one hv).mpr hp.le))
    refine le_trans ?_ hs
    exact le_of_eq (by field_simp;ring)
  rw [mean,show -(d:ℝ)/((q:ℝ)-1) = d*(-(1/((q:ℝ)-1))) by ring,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he _) hv.le

end MeanO50
#print axioms MeanO50.test
#print axioms MeanO50.lower
#print axioms MeanO50.exponential
