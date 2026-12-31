module
public import WordCountOne114
public import Factor111

@[expose] public section

/-! There is a bijection between valid paired words and pairs of valid
one-coordinate words. Hence the count is the square of the single count. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
variable {q : ℕ}

theorem card_pair114 (hq : 3 ≤ q) (a : Cell q) (d : ℕ) :
    ((univ.filter (fun z : Fin d → Cell q => valid a z)).card : ℝ) =
      (((q:ℝ)-1)^d * Draw84.p d (q-1))^2 := by
  rw [sq]
  conv_rhs => lhs; rw [←card_one114 hq a.1 d]
  conv_rhs => rhs; rw [←card_one114 hq a.2 d]
  rw [←sum_boole,←sum_boole,←sum_boole,←Equiv.sum_comp (joinWords111 d q),
    Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : valid a (joinWords111 d q (x,y)) ↔
      validOne114 a.1 x ∧ validOne114 a.2 y := valid_join111 a x y
  by_cases hx : validOne114 a.1 x <;> simp [he,hx]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.card_one114
#print axioms PaperB.Overlap107.card_pair114
