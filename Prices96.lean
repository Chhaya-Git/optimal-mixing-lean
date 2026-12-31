module
public import Grid95
public import Coupons38

@[expose] public section

namespace PaperB.Redraw93
open Finset

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {G : Network V} {blank : C} {A : V → Finset C} {s : V → C}
    {y : V} {J : Finset V}

theorem full_prob (G : Network V) (blank : C) (A : V → Finset C) (s : V → C)
    (y : V) (i : C) :
    ((fullRule G blank A).draw s y).p i =
      if i ∈ (actual G blank A s).legal y then 1/(size G blank A s y:ℝ) else 0 := by
  rw [← actual_size]
  rfl

theorem full_half (hy : y ∈ flexible G blank A s) (i : C) :
    ((fullRule G blank A).draw s y).p i ≤ 1/2 := by
  rw [full_prob, ← actual_size]
  split
  · apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (actual G blank A s).flexible y hy
  · norm_num

/-- The collision probability of a uniform draw is the reciprocal list
size. This identity includes singleton lists. -/
theorem full_square (G : Network V) (blank : C) (A : V → Finset C) (s : V → C)
    (y : V) :
    ∑ i, ((fullRule G blank A).draw s y).p i ^ 2 = 1/(size G blank A s y:ℝ) := by
  let q := (fullRule G blank A).draw s y
  calc
    ∑ i, q.p i ^ 2 = ∑ i, q.p i * (1/(size G blank A s y:ℝ)) := by
      apply sum_congr rfl
      intro i _
      unfold q
      rw [full_prob, sq]
      split <;> simp
    _ = _ := by rw [← sum_mul, q.total, one_mul]

theorem collision_eq (G : Network V) (blank : C) (A : V → Finset C) (s : V → C)
    (J : Finset V) :
    Coupon.collision (J.toList.map ((fullRule G blank A).draw s)) =
      ∑ y ∈ J, 1/(size G blank A s y:ℝ) := by
  rw [Coupon.collision, List.map_map, Finset.sum_map_toList]
  exact sum_congr rfl fun y _ => full_square G blank A s y

theorem draws_half (hJ : J ⊆ flexible G blank A s) :
    ∀ q ∈ J.toList.map ((fullRule G blank A).draw s), ∀ i, q.p i ≤ 1/2 := by
  intro q hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact full_half (hJ (mem_toList.mp hy))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.full_prob
#print axioms PaperB.Redraw93.full_half
#print axioms PaperB.Redraw93.full_square
#print axioms PaperB.Redraw93.collision_eq
#print axioms PaperB.Redraw93.draws_half
