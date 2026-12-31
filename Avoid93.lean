module
public import Coupons38

@[expose] public section

namespace PaperB.Redraw93
open Real Finset

/-- If no single draw selects i with probability greater than one half,
twice the total probability bounds the logarithmic cost of avoiding i. -/
theorem avoid_other {V C : Type*} [Fintype C] (D : Finset V) (q : V → Coupon.Draw C)
    (i : C) {K : ℝ} (hs : ∀ y ∈ D, (q y).p i ≤ 1/2)
    (ht : (∑ y ∈ D, (q y).p i) ≤ K) :
    exp (-2*K) ≤ ∏ y ∈ D, (1 - (q y).p i) := by
  refine (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by norm_num : (-2:ℝ) ≤ 0))).trans ?_
  rw [Finset.mul_sum, exp_sum]
  refine prod_le_prod₀ (fun y _ => (exp_pos _).le) ?_
  intro y hy
  apply le_trans _ (Coupon.avoid (hs y hy))
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hs y hy) ((q y).pos i)])

theorem miss_prod {V C : Type*} [Fintype C] (D : Finset V) (q : V → Coupon.Draw C)
    (i : C) : Coupon.miss (D.toList.map q) i = ∏ y ∈ D, (1 - (q y).p i) := by
  rw [Coupon.miss, List.map_map]
  exact Finset.prod_map_toList D _

end PaperB.Redraw93
#print axioms PaperB.Redraw93.avoid_other
#print axioms PaperB.Redraw93.miss_prod
