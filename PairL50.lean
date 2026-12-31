module
public import FactorialL50

@[expose] public section

/-! Apply the tangent bound for the logarithm to the two marginal factors of one colour pair. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace PairL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
def budget (m : ℕ) := 1+log (2*(m:ℝ)+1)

lemma tilt (n : ℕ) (h : 0 ≤ u) :
    u^n ≤ exp (u-n)*(n:ℝ)^n := by
  by_cases hn : n = 0
  · subst n
    simp [h]
  have hp : 0 < (n:ℝ) := by positivity
  have hu : u/n ≤ exp (u/n-1) := by linarith [add_one_le_exp (u/n-1)]
  have hv := pow_le_pow_left₀ (by positivity) hu n
  rw [div_pow,div_le_iff₀ (by positivity),← exp_nat_mul,
    show (n:ℝ)*(u/n-1) = u-n by field_simp] at hv
  exact hv

lemma rearrange (n : ℕ) (hp : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (n:ℝ)^n ≤ exp (b*c/a-n)*a^n*((n:ℝ)/b)^n*((n:ℝ)/c)^n := by
  have he := tilt (u:=b*c/a) n (by positivity)
  have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ a^n/b^n/c^n*(n:ℝ)^n by positivity)
  rwa [div_pow,mul_pow,show b^n*c^n/a^n*(a^n/b^n/c^n*(n:ℝ)^n)=(n:ℝ)^n by field_simp,
    show exp (b*c/a-n)*(n:ℝ)^n*(a^n/b^n/c^n*(n:ℝ)^n) =
       exp (b*c/a-n)*a^n*((n:ℝ)/b)^n*((n:ℝ)/c)^n by rw [div_pow,div_pow]; ring] at ht

theorem pair (n m : ℕ) (hn : n ≤ 2*m) (hp : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : n ≠ 0 → 0 < b ∧ 0 < c ∧ u = n/b ∧ w = n/c) :
    (n.factorial:ℝ) ≤ exp (budget m - n + (b*c/a-n))*a^n*(u^n*w^n) := by
  rw [exp_add]
  refine (FactorialL50.price n m hn).trans ?_
  change exp (budget m-n)*(n:ℝ)^n ≤ _
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  by_cases he : n=0
  · subst n
    simp [show 0 ≤ b*c/a by positivity]
  obtain ⟨hb',hc',rfl,rfl⟩ := hu he
  exact (rearrange n hp hb' hc').trans_eq (by ring)

end PairL50
#print axioms PairL50.pair
