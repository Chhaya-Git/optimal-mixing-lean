module
public import RootBound116

@[expose] public section

/-! The compatibility graphs on one colour and on two colours. The
quadratic forms on these graphs can be computed exactly by removing
the forbidden row and column. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q : ℕ}

def oneN117 (i : Fin q) := univ.erase i

def twoN117 (a : Cell q) := (univ.erase a.1) ×ˢ (univ.erase a.2)

theorem one_mem117 (i j : Fin q) : j ∈ oneN117 i ↔ j ≠ i := by
  simp [oneN117]

theorem two_mem117 (a b : Cell q) : b ∈ twoN117 a ↔ compat a b := by
  simp [twoN117,compat]

theorem one_sym117 (i j : Fin q) : j ∈ oneN117 i ↔ i ∈ oneN117 j := by
  rw [one_mem117,one_mem117]
  exact ne_comm

theorem two_sym117 (a b : Cell q) : b ∈ twoN117 a ↔ a ∈ twoN117 b := by
  rw [two_mem117,two_mem117]
  exact and_congr ne_comm ne_comm

theorem one_degree117 (hq : 3 ≤ q) (i : Fin q) :
    ((oneN117 i).card:ℝ) = (q:ℝ)-1 := by
  rw [oneN117,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega),Nat.cast_one]

theorem two_degree117 (hq : 3 ≤ q) (a : Cell q) :
    ((twoN117 a).card:ℝ) = ((q:ℝ)-1)^2 := by
  change (((oneN117 a.1) ×ˢ (oneN117 a.2)).card:ℝ) = _
  rw [card_product,Nat.cast_mul,one_degree117 hq,one_degree117 hq,sq]

theorem one_form117 (r : Fin q → ℝ) :
    (∑ i, ∑ j ∈ oneN117 i, r i * r j) = (∑ i, r i)^2 - ∑ i, (r i)^2 := by
  simp only [oneN117,←mul_sum,sum_erase_eq_sub (mem_univ _),sum_sub_distrib,
    ←sum_mul,sq]

theorem one_cross117 (r : Fin q → ℝ) (h : ∑ i, r i = 0) :
    (∑ i, ∑ j ∈ oneN117 i, r i * r j) = -∑ i, (r i)^2 := by
  rw [one_form117,h]
  ring

theorem two_sum117 (r : Cell q → ℝ) (a : Cell q) :
    (∑ b ∈ twoN117 a, r b) =
      (∑ b, r b) - (∑ j, r (a.1,j)) - (∑ i, r (i,a.2)) + r a := by
  rw [twoN117,sum_product,Fintype.sum_prod_type]
  simp only [sum_erase_eq_sub (mem_univ _),sum_sub_distrib]
  ring

theorem two_form117 (r : Cell q → ℝ) :
    (∑ a, ∑ b ∈ twoN117 a, r a * r b) =
      (∑ a, r a)^2 - (∑ i, (∑ j, r (i,j))^2) -
        (∑ j, (∑ i, r (i,j))^2) + ∑ a, (r a)^2 := by
  have hr : ∑ a : Cell q, r a * (∑ j, r (a.1,j)) = ∑ i, (∑ j, r (i,j))^2 := by
    rw [Fintype.sum_prod_type]
    simp only [←sum_mul,sq]
  have hc : ∑ a : Cell q, r a * (∑ i, r (i,a.2)) = ∑ j, (∑ i, r (i,j))^2 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [←sum_mul,sq]
  simp only [←mul_sum,two_sum117,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [hr,hc,←sum_mul]
  simp only [sq]

theorem two_cross117 (r : Cell q → ℝ) (h : ∑ a, r a = 0) :
    (∑ a, ∑ b ∈ twoN117 a, r a * r b) ≤ ∑ a, (r a)^2 := by
  rw [two_form117,h]
  have hr : 0 ≤ ∑ i, (∑ j, r (i,j))^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ ∑ j, (∑ i, r (i,j))^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hr,hc]

/-- The nonnegative constants used in the completed square. -/
theorem one_cross_zero117 (r : Fin q → ℝ) (h : ∑ i, r i = 0) :
    (∑ i, ∑ j ∈ oneN117 i, r i * r j) ≤ 0 * ∑ i, (r i)^2 := by
  rw [one_cross117 r h,zero_mul]
  exact neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _)

theorem two_cross_one117 (r : Cell q → ℝ) (h : ∑ a, r a = 0) :
    (∑ a, ∑ b ∈ twoN117 a, r a * r b) ≤ 1 * ∑ a, (r a)^2 := by
  rw [one_mul]
  exact two_cross117 r h

theorem two_tight117 (r : Cell q → ℝ) (h : ∑ a, r a = 0) :
    (∑ a, ∑ b ∈ twoN117 a, r a * r b) = (∑ a, (r a)^2) ↔
      (∀ i, (∑ j, r (i,j)) = 0) ∧ (∀ j, (∑ i, r (i,j)) = 0) := by
  rw [two_form117,h]
  constructor
  · intro he
    have zero {z : ℝ} (hz : z^2 ≤ 0) : z = 0 :=
      by by_contra hn; exact (sq_pos_of_ne_zero hn).not_ge hz
    have hr : 0 ≤ ∑ i, (∑ j, r (i,j))^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hc : 0 ≤ ∑ j, (∑ i, r (i,j))^2 := sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · intro i
      exact zero ((single_le_sum (f:=fun i => (∑ j, r (i,j))^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans (by linarith only [he,hc]))
    intro j
    exact zero ((single_le_sum (f:=fun j => (∑ i, r (i,j))^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans (by linarith only [he,hr]))
  rintro ⟨hr,hc⟩
  simp [hr,hc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_mem117
#print axioms PaperB.Overlap107.two_mem117
#print axioms PaperB.Overlap107.one_sym117
#print axioms PaperB.Overlap107.two_sym117
#print axioms PaperB.Overlap107.one_degree117
#print axioms PaperB.Overlap107.two_degree117
#print axioms PaperB.Overlap107.one_form117
#print axioms PaperB.Overlap107.one_cross117
#print axioms PaperB.Overlap107.two_sum117
#print axioms PaperB.Overlap107.two_form117
#print axioms PaperB.Overlap107.two_cross117
#print axioms PaperB.Overlap107.one_cross_zero117
#print axioms PaperB.Overlap107.two_cross_one117
#print axioms PaperB.Overlap107.two_tight117
