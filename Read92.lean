module
public import ConditionY50

@[expose] public section

/-! Lower tail of the sum of indicator tests when each exposed
Bernoulli coordinate affects at most two of the tests. -/
noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset Real BitsT50

theorem read_two_tail {E I : Type*} {p L A : ℝ} {l : List E}
    (J : Finset I) (X : I → Bits E → ℝ) (P : Bits E → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (two : FinnerT50.Two J l X)
    (bits : ∀ i ∈ J, ∀ s, X i s = 0 ∨ X i s = 1)
    (low : ∀ s, P s → ∑ i ∈ J, X i s ≤ L) (s : Bits E)
    (ha : A ≤ ∑ i ∈ J, mean p l (X i) s) :
    mean p l (fun t => Rare44.ind (P t)) s ≤ exp (L/2 - A/4) := by
  let F := fun i t => exp ((-1/2) * X i t)
  have htwo : FinnerT50.Two J l F := by
    intro e he
    obtain ⟨i, j, hij⟩ := two e he
    refine ⟨i, j, fun k hk hi hj u v huv => ?_⟩
    unfold F
    rw [hij k hk hi hj u v huv]
  have each (i) (hi : i ∈ J) :
      mean p l (fun t => (F i t)^2) s ≤ exp ((-1/2) * mean p l (X i) s) := by
    have hb (t) : (F i t)^2 ≤ 1 + (-1/2) * X i t := by
      have hx := bits i hi t
      have h0 : 0 ≤ X i t := by rcases hx with h|h <;> simp [h]
      have h1 : X i t ≤ 1 := by rcases hx with h|h <;> simp [h]
      unfold F
      rw [pow_two, ← exp_add, show (-1/2) * X i t + (-1/2) * X i t = -X i t by ring]
      linarith only [MissT50.laplace h0 h1]
    refine (BitsT50.mono hp hp' hb l s).trans ?_
    rw [BitsT50.add, BitsT50.const, BitsT50.mul, add_comm]
    exact add_one_le_exp _
  have moment : mean p l (fun t => ∏ i ∈ J, F i t) s ≤ exp (-(A/4)) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    refine (FinnerT50.joint hp hp' htwo (fun i _ t => (exp_pos _).le) s).trans ?_
    refine (prod_le_prod₀
      (fun i _ => BitsT50.nn hp hp' (fun _ => sq_nonneg _) l s) each).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum, pow_two, ← exp_add]
    exact exp_le_exp.mpr (by linarith only [ha])
  have hind (t) : Rare44.ind (P t) ≤ exp (L/2) * ∏ i ∈ J, F i t := by
    unfold F
    rw [← Real.exp_sum, ← Finset.mul_sum, ← exp_add]
    by_cases h : P t
    · rw [Rare44.ind_pos h]
      exact Real.one_le_exp_iff.mpr (by linarith only [low t h])
    · rw [Rare44.ind_neg h]
      exact (exp_pos _).le
  refine (BitsT50.mono hp hp' hind l s).trans ?_
  rw [BitsT50.mul, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_left moment (exp_pos _).le

end PaperB.Tables92

#print axioms PaperB.Tables92.read_two_tail
