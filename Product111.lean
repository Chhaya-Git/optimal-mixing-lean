module
public import Mix111
public import EqualRows108

@[expose] public section

/-! Separate a word of pairs into a pair of words. At the product law
the two coverage tests factor. A draw outside the required rows or columns
can be treated as a blank, so no support hypothesis is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ}

def joinWords111 (d q : ℕ) :
    ((Fin d → Fin q) × (Fin d → Fin q)) ≃ (Fin d → Cell q) where
  toFun xy := fun k => (xy.1 k,xy.2 k)
  invFun z := (fun k => (z k).1,fun k => (z k).2)
  left_inv _ := rfl
  right_inv _ := rfl

def see111 (i : Fin q) (x : Fin d → Fin q) := ∀ j ≠ i, ∃ k, x k = j

theorem see_row111 (t : Cell q → ℝ) (i : Fin q) (d : ℕ) :
    chance (d:=d) (see111 i) (lineRow t) = rowHit t d (univ.erase i) := by
  unfold rowHit chance
  rw [← Equiv.sum_comp (joinWords111 d q),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have he (y : Fin d → Fin q) :
      rowEvent (univ.erase i) 0 (joinWords111 d q (x,y)) ↔ see111 i x := by
    simp [rowEvent,see111,joinWords111]
  by_cases h : see111 i x
  · simp only [wordWeight,ite_eq_left h,he]
    exact Fintype.prod_sum (fun k j => t (x k,j))
  simp [wordWeight,he,h]

theorem transpose_law111 (ht : Law t) : Law (fun b : Cell q => t (b.2,b.1)) := by
  refine ⟨fun i => ht.nn _,?_⟩
  have h := ht.total
  rw [Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type,sum_comm]
  exact h

theorem see_le111 (ht : Law t) (i : Fin q) (d : ℕ) (hq : 2 ≤ q) :
    chance (d:=d) (see111 i) (lineRow t) ≤ Draw84.p d (q-1) := by
  have hcard : (univ.erase i).card = q-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [see_row111]
  exact (rowHit_uniform ht d (show (univ.erase i).Nonempty by
    rw [← card_pos,hcard]; omega)).trans_eq (by rw [hcard])

theorem product_factor111 (ht : Law t) (a : Cell q) (d : ℕ) :
    chance (d:=d) (valid a) (product111 t) ≤
      chance (d:=d) (see111 a.1) (lineRow t) *
      chance (d:=d) (see111 a.2) (lineCol t) := by
  unfold chance
  rw [← Equiv.sum_comp (joinWords111 d q),Fintype.sum_prod_type,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hr : 0 ≤ wordWeight (see111 a.1) (lineRow t) x := by
    unfold wordWeight
    split
    · exact prod_nonneg fun _ _ => (lineRow_law ht).nn _
    exact le_rfl
  have hc : 0 ≤ wordWeight (see111 a.2) (lineCol t) y := by
    unfold wordWeight
    split
    · exact prod_nonneg fun _ _ => (lineRow_law (transpose_law111 ht)).nn _
    exact le_rfl
  by_cases h : valid a (joinWords111 d q (x,y))
  · have hx : see111 a.1 x := h.2.1
    have hy : see111 a.2 y := h.2.2
    simp only [wordWeight,ite_eq_left h,ite_eq_left hx,ite_eq_left hy,product111,
      prod_mul_distrib]
    exact le_rfl
  rw [wordWeight,ite_eq_right h]
  exact mul_nonneg hr hc

theorem product_cover_ge_two111 (ht : Law t) (a : Cell q) (hq : 2 ≤ q) :
    chance (d:=d) (valid a) (product111 t) ≤ Draw84.p d (q-1)^2 := by
  rw [sq]
  have h₁ := see_le111 ht a.1 d hq
  have h₂ : chance (d:=d) (see111 a.2) (lineCol t) ≤ Draw84.p d (q-1) :=
    see_le111 (transpose_law111 ht) a.2 d hq
  refine (product_factor111 ht a d).trans (mul_le_mul h₁ h₂ ?_
    (Draw84.p_nonneg (by omega) d))
  rw [show lineCol t = lineRow (fun b : Cell q => t (b.2,b.1)) from rfl,see_row111]
  exact rowHit_nonneg (transpose_law111 ht) _ _

theorem product_cover111 {q d : ℕ} {t : Cell q → ℝ} (ht : Law t) (a : Cell q) :
    chance (d:=d) (valid a) (product111 t) ≤ Draw84.p d (q-1)^2 := by
  by_cases hq : 2 ≤ q
  · exact product_cover_ge_two111 ht a hq
  have ha := a.1.isLt
  have hq' : q = 1 := by omega
  subst q
  cases d with
  | zero =>
    simp [chance,wordWeight,Draw84.p,Draw84.cover]
    exact (card_filter_le _ _).trans_eq (card_singleton _)
  | succ d =>
    have hn (z : Fin (d+1) → Cell 1) : ¬valid a z := by
      intro hv
      exact (hv.1 0).1 (Subsingleton.elim _ _)
    simp only [chance,wordWeight,hn,ite_false,sum_const_zero]
    exact sq_nonneg _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.see_row111
#print axioms PaperB.Overlap107.see_le111
#print axioms PaperB.Overlap107.product_factor111
#print axioms PaperB.Overlap107.product_cover111
