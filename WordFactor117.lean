module
public import Marginals117
public import ProductPhi114

@[expose] public section

/-! Independently chosen valid words give the full paired word law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {q d : ℕ}

theorem words_product117 (hq : 3 ≤ q) (a : Cell q) (x y : Fin d → Fin q) :
    productWord114 d a (joinWords111 d q (x,y)) =
      oneWord114 d a.1 x * oneWord114 d a.2 y := by
  have h : valid a (joinWords111 d q (x,y)) ↔
      validOne114 a.1 x ∧ validOne114 a.2 y := valid_join111 a x y
  rw [productWord114,oneWord114,oneWord114,card_pair114 hq,card_one114 hq,card_one114 hq]
  by_cases hx : validOne114 a.1 x <;> by_cases hy : validOne114 a.2 y <;>
    simp [h,hx,hy,sq]

theorem factor_prob117 (hq : 3 ≤ q) (a : Cell q)
    (E : (Fin d → Cell q) → Prop)
    (I J : (Fin d → Fin q) → Prop)
    [DecidablePred E] [DecidablePred I] [DecidablePred J]
    (h : ∀ x y, E (joinWords111 d q (x,y)) ↔ I x ∧ J y) :
    (∑ z, if E z then productWord114 d a z else 0) =
      (∑ x, if I x then oneWord114 d a.1 x else 0) *
      ∑ y, if J y then oneWord114 d a.2 y else 0 := by
  rw [←Equiv.sum_comp (joinWords111 d q),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [words_product117 hq]
  by_cases hx : I x <;> by_cases hy : J y <;> simp [h,hx,hy]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.words_product117
#print axioms PaperB.Overlap107.factor_prob117
