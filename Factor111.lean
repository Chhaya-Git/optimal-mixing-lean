module
public import Both111
public import Product111

@[expose] public section

/-! At the product table the two projection words are independent.
The fixed first letter must itself be allowed. Every required letter
other than the first must occur in the tail, which cannot repeat it. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ}

def lineValid111 (i : Fin q) (x : Fin d → Fin q) :=
  (∀ k, x k ≠ i) ∧ (∀ j ≠ i, ∃ k, x k = j)

def lineBoth111 (i j : Fin q) (x : Fin d → Fin q) :=
  lineValid111 i (Fin.cons j x) ∧ ∀ k, x k ≠ j

theorem lineBoth_iff111 (i j : Fin q) (x : Fin d → Fin q) :
    lineBoth111 i j x ↔ j ≠ i ∧ (∀ k, x k ≠ i) ∧
      (∀ l ≠ i, j = l ∨ ∃ k, x k = l) ∧ ∀ k, x k ≠ j := by
  simp only [lineBoth111,lineValid111,Fin.forall_fin_succ,Fin.exists_fin_succ,
    Fin.cons_zero,Fin.cons_succ,and_assoc]

theorem valid_join111 (a : Cell q) (x y : Fin d → Fin q) :
    valid a (joinWords111 d q (x,y)) ↔
      lineValid111 a.1 x ∧ lineValid111 a.2 y := by
  simp only [valid,compat,lineValid111,joinWords111,Equiv.coe_fn_mk,forall_and]
  tauto

theorem both_join111 (a b : Cell q) (x y : Fin d → Fin q) :
    both111 a b (joinWords111 d q (x,y)) ↔
      lineBoth111 a.1 b.1 x ∧ lineBoth111 a.2 b.2 y := by
  have he : Fin.cons b (joinWords111 d q (x,y)) =
      joinWords111 (d+1) q (Fin.cons b.1 x,Fin.cons b.2 y) := by
    funext k
    cases k using Fin.cases <;> simp [joinWords111]
  rw [both111,he,valid_join111,lineBoth111,lineBoth111]
  change ((_ ∧ _) ∧ ∀ i, x i ≠ b.1 ∧ y i ≠ b.2) ↔ _
  rw [forall_and]
  tauto

theorem chance_factor111 (t : Cell q → ℝ) (E : (Fin d → Cell q) → Prop)
    (F G : (Fin d → Fin q) → Prop)
    (h : ∀ x y, E (joinWords111 d q (x,y)) ↔ F x ∧ G y) :
    chance E (product111 t) = chance F (lineRow t) * chance G (lineCol t) := by
  unfold chance
  rw [← Equiv.sum_comp (joinWords111 d q),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : F x
  · by_cases hy : G y
    · simp only [wordWeight,ite_eq_left ((h x y).mpr ⟨hx,hy⟩),ite_eq_left hx,
        ite_eq_left hy,product111,prod_mul_distrib]
      rfl
    · simp [wordWeight,h x y,hy]
  · simp [wordWeight,h x y,hx]

theorem valid_factor111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) :
    chance (d:=d) (valid a) (product111 t) =
      chance (d:=d) (lineValid111 a.1) (lineRow t) *
      chance (d:=d) (lineValid111 a.2) (lineCol t) :=
  chance_factor111 t _ _ _ (valid_join111 a)

theorem both_factor111 (d : ℕ) (a b : Cell q) (t : Cell q → ℝ) :
    chance (d:=d) (both111 a b) (product111 t) =
      chance (d:=d) (lineBoth111 a.1 b.1) (lineRow t) *
      chance (d:=d) (lineBoth111 a.2 b.2) (lineCol t) :=
  chance_factor111 t _ _ _ (both_join111 a b)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lineBoth_iff111
#print axioms PaperB.Overlap107.valid_join111
#print axioms PaperB.Overlap107.both_join111
#print axioms PaperB.Overlap107.chance_factor111
#print axioms PaperB.Overlap107.valid_factor111
#print axioms PaperB.Overlap107.both_factor111
