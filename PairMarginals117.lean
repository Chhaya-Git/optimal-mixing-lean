module
public import WordFactor117

@[expose] public section

/-! Paired assignments have a product jump kernel at distinct slots. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000
variable {q d : ℕ}

theorem pair_one117 (hq : 3 ≤ q) (hd : q-1 ≤ d) (a : Cell q)
    (i : Fin d) (b : Cell q) :
    (∑ z, if z i = b then productWord114 d a z else 0) =
      if b ∈ twoN117 a then 1/((q:ℝ)-1)^2 else 0 := by
  have he (x y : Fin d → Fin q) :
      joinWords111 d q (x,y) i = b ↔ x i = b.1 ∧ y i = b.2 := by
    simp [joinWords111,Prod.ext_iff]
  rw [factor_prob117 hq a (fun z => z i = b) (fun x => x i = b.1) (fun y => y i = b.2) he,
    one_marginal117 hq hd,one_marginal117 hq hd]
  by_cases h₁ : b.1 ≠ a.1 <;> by_cases h₂ : b.2 ≠ a.2 <;>
    simp [one_mem117,two_mem117,compat,h₁,h₂,sq]

theorem pair_two117 (hq : 3 ≤ q) (hd : q-1 ≤ d) (a : Cell q)
    (i j : Fin d) (hij : i ≠ j) (b c : Cell q) :
    (∑ z, if z i = b ∧ z j = c then productWord114 d a z else 0) =
      if b ∈ twoN117 a ∧ c ∈ twoN117 a then
        pairJump117 (theta116 d (q-1)) b c / ((q:ℝ)-1)^2 else 0 := by
  have he (x y : Fin d → Fin q) :
      (joinWords111 d q (x,y) i = b ∧ joinWords111 d q (x,y) j = c) ↔
      (x i = b.1 ∧ x j = c.1) ∧ (y i = b.2 ∧ y j = c.2) := by
    simp only [joinWords111,Equiv.coe_fn_mk,Prod.ext_iff]
    tauto
  rw [factor_prob117 hq a (fun z => z i = b ∧ z j = c)
    (fun x => x i = b.1 ∧ x j = c.1) (fun y => y i = b.2 ∧ y j = c.2) he,
    two_marginal117 hq hd _ _ _ hij,two_marginal117 hq hd _ _ _ hij]
  simp only [one_mem117,two_mem117,compat,pairJump117,sq]
  split_ifs <;> first | exact div_mul_div_comm _ _ _ _ | exact zero_mul _ | exact mul_zero _ | tauto

theorem pair_second117 (hq : 3 ≤ q) (hd : q-1 ≤ d) (u : Cell q → Cell q → ℝ) :
    (∑ a, ∑ z, productWord114 d a z * (∑ i, u a (z i))^2) =
      (d:ℝ)/((q:ℝ)-1)^2 * varForm117 twoN117 (pairJump117 (theta116 d (q-1))) d u := by
  unfold varForm117 normSq117 slotForm117
  rw [mul_sum,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun a _ => covariance117 (by omega) (pair_one117 hq hd a)
    (pair_two117 hq hd a) (u a)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pair_one117
#print axioms PaperB.Overlap107.pair_two117
#print axioms PaperB.Overlap107.pair_second117
