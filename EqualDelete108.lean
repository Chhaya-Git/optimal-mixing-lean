module
public import EqualRows108

@[expose] public section

/-! Deleting a set of columns. Both the weight of the deletion event and
the row law conditional on deletion are kept exact. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ} {B : Finset (Fin q)}

def survive (t : Cell q → ℝ) (B : Finset (Fin q)) :=
  1 - ∑ j ∈ B, lineCol t j

def deleted (t : Cell q → ℝ) (B : Finset (Fin q)) (a : Cell q) :=
  if a.2 ∈ B then 0 else t a / survive t B

def missCols (B : Finset (Fin q)) (z : Fin d → Cell q) :=
  ∀ k, (z k).2 ∉ B

def offRow (t : Cell q → ℝ) (i : Fin q) := lineRow t i - t (i,i)
def coupon (d : ℕ) (t : Cell q → ℝ) (i : Fin q) := 1-exp (-(d:ℝ)*offRow t i)

theorem deleted_law (ht : Law t) (hB : 0 < survive t B) : Law (deleted t B) := by
  constructor
  · intro a
    unfold deleted
    split
    · exact le_rfl
    exact div_nonneg (ht.nn a) hB.le
  have h : ∑ j, lineCol t j = 1 := by
    have he := ht.total
    rw [Fintype.sum_prod_type] at he
    unfold lineCol
    rw [sum_comm]
    exact he
  have hx : ∑ j ∈ Bᶜ, lineCol t j = survive t B :=
    eq_sub_of_add_eq ((sum_compl_add_sum B (lineCol t)).trans h)
  rw [Fintype.sum_prod_type,sum_comm,←sum_compl_add_sum B]
  have h₁ (j : Fin q) (hj : j ∈ Bᶜ) : ∑ i, deleted t B (i,j) = lineCol t j/survive t B := by
    simp [deleted,mem_compl.mp hj,lineCol,← sum_div]
  have h₂ (j : Fin q) (hj : j ∈ B) : ∑ i, deleted t B (i,j) = 0 := by simp [deleted,hj]
  rw [sum_congr rfl h₁,sum_congr (s₁:=B) rfl h₂,sum_const_zero,add_zero,←sum_div,hx,div_self hB.ne']

theorem chance_delete (E : (Fin d → Cell q) → Prop) (hB : 0 < survive t B) :
    chance (fun z => E z ∧ missCols B z) t = survive t B ^ d * chance E (deleted t B) := by
  unfold chance
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : E z
  · by_cases h : missCols B z
    · have hs (i : Fin d) : deleted t B (z i) = t (z i)/survive t B :=
        ite_eq_right (h i)
      simp only [wordWeight,ite_eq_left he,ite_eq_left (And.intro he h),hs,prod_div_distrib,
        prod_const,card_univ,Fintype.card_fin,mul_div_cancel₀ _ (pow_ne_zero _ hB.ne')]
    · have hz : ∏ i, deleted t B (z i) = 0 := by
        unfold missCols at h
        push Not at h
        obtain ⟨i,hi⟩ := h
        exact prod_eq_zero (mem_univ i) (by simp [deleted,hi])
      simp [wordWeight,h,hz]
  · simp [wordWeight,he]

theorem deleted_line (ht : Law t) (hB : 0 < survive t B) {i : Fin q} (hi : i ∈ B) :
    lineRow (deleted t B) i ≤ offRow t i / survive t B := by
  have he : offRow t i = ∑ j ∈ univ.erase i, t (i,j) := by
    rw [sum_erase_eq_sub (mem_univ _)]
    rfl
  have hz : deleted t B (i,i) = 0 := by simp [deleted,hi]
  rw [he,sum_div,lineRow,←sum_erase_add _ _ (mem_univ i),hz,add_zero]
  refine sum_le_sum fun j _ => ?_
  unfold deleted
  split
  · exact div_nonneg (ht.nn _) hB.le
  exact le_rfl

theorem coupon_price {y z : ℝ} (hy : 0 ≤ y) (hz : 1/2 ≤ z) :
    min 1 (y/z) ≤ 4*(1-exp (-y)) := by
  have he : y ≤ (1-exp (-y))*(1+y) := by
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos (-y)).le
    rw [←exp_add,neg_add_cancel,exp_zero] at ha
    linarith only [ha]
  have hn : 0 ≤ 1-exp (-y) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rcases le_total y 1 with h|h
  · refine (min_le_right _ _).trans ?_
    have h₁ : y/z ≤ 2*y := (div_le_iff₀ (by linarith)).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hz hy])
    linarith only [he,h₁,mul_le_mul_of_nonneg_left h hn]
  exact (min_le_left _ _).trans (by
    nlinarith only [he,h,mul_le_mul_of_nonneg_right h (exp_pos (-y)).le,exp_pos (-y)])

theorem deleted_price (ht : Law t) (hB : 1/2 ≤ survive t B) (d : ℕ)
    {i : Fin q} (hi : i ∈ B) :
    min 1 ((d:ℝ) * lineRow (deleted t B) i) ≤ 4*coupon d t i := by
  have hrow : 0 ≤ offRow t i := sub_nonneg.mpr
    (single_le_sum (f:=fun j => t (i,j)) (fun j _ => ht.nn _) (mem_univ i))
  rw [coupon,neg_mul]
  refine le_trans ?_ (coupon_price (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hrow) hB)
  rw [mul_div_assoc]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (deleted_line ht (by linarith only [hB]) hi) (Nat.cast_nonneg _))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.deleted_law
#print axioms PaperB.Overlap107.chance_delete
#print axioms PaperB.Overlap107.deleted_line
#print axioms PaperB.Overlap107.coupon_price
#print axioms PaperB.Overlap107.deleted_price
