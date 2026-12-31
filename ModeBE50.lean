module
public import AutBE50

@[expose] public section

/-! Sampling the empirical law hits its own histogram with at most a polynomial loss. -/
noncomputable section
open scoped Classical
open Finset Real
namespace ModeBE50
set_option maxHeartbeats 1700000
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : X → I} {f : I → ℕ} {n d m s t : ℕ}

open HistBE50

def price (I : Type*) [Fintype I] (n : ℕ) :=
  (Fintype.card I:ℝ)*(1+log (2*n+1))

def empirical (f : I → ℕ) (n : ℕ) (i : I) : ℝ := f i/(n:ℝ)

def likelihood (p : I → ℝ) (f : I → ℕ) := ∏ i, p i^f i

lemma lower (n : ℕ) : exp (-(n:ℝ)) * (n:ℝ)^n ≤ n.factorial := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine le_trans ?_ (Stirling.le_factorial_stirling n)
  rw [div_pow,← exp_nat_mul,mul_one,exp_neg,inv_mul_eq_div]
  refine le_mul_of_one_le_left (by positivity) ?_
  rw [le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_three,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg (α:=ℝ) n)]

lemma law (h : ∑ i, f i = n) (hn : 0 < n) : DrawO50.Law (empirical f n) := by
  refine ⟨fun i => by unfold empirical; positivity,?_⟩
  unfold empirical
  rw [← sum_div,← Nat.cast_sum,h,div_self (by positivity)]

lemma bound (h : ∑ i, f i = n) (hn : 0 < n) :
    (∏ i, ((f i).factorial:ℝ)) ≤
      exp (price I n)*n.factorial*likelihood (empirical f n) f := by
  have ht (i : I) : f i ≤ n :=
    (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h
  refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg (α:=ℝ) (f i).factorial) (fun i _ =>
    FactorialL50.price (f i) n (by have := ht i; omega))).trans ?_
  rw [prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,← Nat.cast_sum,h,← price,exp_sub,div_eq_mul_inv,← exp_neg]
  have ha : likelihood (empirical f n) f =
      (∏ i, (f i:ℝ)^f i) / (n:ℝ)^n := by
    unfold likelihood empirical
    simp only [div_pow,prod_div_distrib,Finset.prod_pow_eq_pow_sum,h]
  rw [ha]
  have ht := lower n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (exp_pos _).le) (by positivity :
      0 ≤ (∏ i, (f i:ℝ)^f i) / (n:ℝ)^n))
  field_simp
  exact le_rfl

theorem mode (X : Type*) [Fintype X] (h : ∑ i, f i = Fintype.card X)
    (hn : 0 < Fintype.card X) :
    exp (-(price I (Fintype.card X))) ≤
      (slice X f).card*likelihood (empirical f (Fintype.card X)) f := by
  have he := (Nat.cast_le (α:=ℝ)).mpr (AutBE50.volume X f h)
  rw [Nat.cast_mul,Nat.cast_prod] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (bound h hn) (Nat.cast_nonneg _))
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos (Fintype.card X))
  apply le_of_mul_le_mul_right _ hp
  linarith only [ht]

end ModeBE50
#print axioms ModeBE50.mode
