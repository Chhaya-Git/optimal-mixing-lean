module
public import Family95

@[expose] public section

open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V : Type*} [Fintype V]

/-- Doubling a truncation level t adds at most t per entry above t. -/
private lemma double_cut (f : V → ℝ) (t : ℝ) :
    (∑ x, min (f x) (2*t)) ≤ (∑ x, min (f x) t) +
      ((univ.filter fun x => t < f x).card:ℝ)*t := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    rw [min_eq_right h.le, ← two_mul]
    exact min_le_right _ _
  · rename_i h
    rw [min_eq_left (le_of_not_gt h), add_zero]
    exact min_le_left _ _

/-- The dyadic tail saves 4 n v / 2^j from the limiting bound 5 n v
when the sum is truncated at 2^j v. -/
private lemma truncated_grid (f : V → ℝ) {v : ℝ} (hv : 0 < v) (N : ℕ)
    (h : ∀ j : ℕ, j < N →
      ((univ.filter fun x => (2:ℝ)^j*v < f x).card:ℝ) ≤ 2*Fintype.card V/(4:ℝ)^j) :
    (∑ x, min (f x) ((2:ℝ)^N*v)) ≤
      5*Fintype.card V*v - 4*Fintype.card V*v/(2:ℝ)^N := by
  induction N with
  | zero =>
    apply (sum_le_sum (s := univ) (fun x _ => min_le_right (f x) ((2:ℝ)^0*v))).trans_eq
    rw [sum_const, nsmul_eq_mul, card_univ]
    ring
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    refine (double_cut f ((2:ℝ)^j*v)).trans ?_
    apply (add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (mul_le_mul_of_nonneg_right (h j (Nat.lt_succ_self j)) (by positivity : 0 ≤ (2:ℝ)^j*v))).trans_eq
    rw [show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring

/-- The reciprocal sum from the dyadic grid. Values may be set to zero
outside the tested set. At the last threshold at most b entries pay one. -/
theorem reciprocal96 (f : V → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {v b : ℝ} (hv : 0 < v) (N : ℕ)
    (h : ∀ j : ℕ, j < N →
      ((univ.filter fun x => (2:ℝ)^j*v < f x).card:ℝ) ≤ 2*Fintype.card V/(4:ℝ)^j)
    (hN : ((univ.filter fun x => (2:ℝ)^N*v < f x).card:ℝ) ≤ b) :
    (∑ x, f x) ≤ 5*Fintype.card V*v + b := by
  let t := (2:ℝ)^N*v
  have ht : 0 ≤ t := by unfold t; positivity
  have he (x : V) : f x ≤ min (f x) t + if t < f x then (1:ℝ) else 0 := by
    split
    · exact (h1 x).trans (le_add_of_nonneg_left (le_min (h0 x) ht))
    · rename_i hn
      rw [min_eq_left (le_of_not_gt hn), add_zero]
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [sum_add_distrib, sum_boole]
  exact add_le_add ((truncated_grid f hv N h).trans (sub_le_self _ (by positivity))) hN

end PaperB.Redraw93

#print axioms PaperB.Redraw93.reciprocal96
