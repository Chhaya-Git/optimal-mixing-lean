module
public import Orders50Replay

@[expose] public section

/-! An explicit upper bound on the factorial, including the empty pool. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace FactorialL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
lemma decay (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)-1)^n * exp 1 ≤ (n:ℝ)^n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp))
    (show 1-1/(n:ℝ) ≤ exp (-(1/(n:ℝ))) by linarith [add_one_le_exp (-(1/(n:ℝ)))]) n
  rw [← exp_nat_mul,show (n:ℝ) * -(1/n) = -1 by field_simp,
    show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp,div_pow,exp_neg,
    div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (exp_pos _)] at hu
  exact hu

lemma upper (n : ℕ) :
    (n.factorial:ℝ)*exp n ≤ ((n:ℝ)+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((n.factorial:ℝ)*exp n)*((n+1)*exp 1) := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,exp_add]
        ring
      _ ≤ ((n:ℝ)+1)^(n+1)*((n+1)*exp 1) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (((n+2:ℕ):ℝ)-1)^(n+2)*exp 1 := by
        rw [← mul_assoc,← pow_succ,show ((n+2:ℕ):ℝ)-1=(n:ℝ)+1 by push_cast;ring]
      _ ≤ _ := by
        convert decay (n+2) (by omega) using 2
        push_cast
        ring

lemma plus (n : ℕ) : ((n:ℝ)+1)^n ≤ exp 1 * (n:ℝ)^n := by
  by_cases hn : n=0
  · subst n; simp
  have hu := pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(n:ℝ))) n
  rw [← exp_nat_mul,mul_one_div_cancel (by positivity),
    show 1/(n:ℝ)+1 = ((n:ℝ)+1)/n by field_simp;ring,
    div_pow,div_le_iff₀ (by positivity)] at hu
  exact hu

theorem price (n m : ℕ) (hn : n ≤ 2*m) :
    (n.factorial:ℝ) ≤ exp (1+log (2*(m:ℝ)+1)-n)*(n:ℝ)^n := by
  have ht : (n:ℝ)+1 ≤ 2*(m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hn 1
  rw [exp_sub,exp_add,exp_log (by positivity),div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  refine (upper n).trans ?_
  rw [pow_succ]
  exact (mul_le_mul (plus n) ht (by positivity) (by positivity)).trans_eq (by ring)

end FactorialL50
#print axioms FactorialL50.price
