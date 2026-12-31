module
public import Allowed95

@[expose] public section

open scoped Classical
namespace PaperB.Redraw93
open Finset

/-- A symmetric kernel with unit row sums preserves the uniform sum
on any closed class. Rows outside the class need no conditions. -/
theorem invariant {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P]
    (K : X → X → ℝ) (mass : ∀ x, P x → ∑ y, K x y = 1)
    (closed : ∀ x, P x → ∀ y, K x y ≠ 0 → P y)
    (symm : ∀ x, P x → ∀ y, P y → K x y = K y x) (f : X → ℝ) :
    (∑ x : {x // P x}, ∑ y, K x.val y * f y) = ∑ x : {x // P x}, f x.val := by
  have restrict (g : X → ℝ) (hg : ∀ y, ¬ P y → g y = 0) :
      (∑ y, g y) = ∑ y : {x // P x}, g y.val := by
    rw [← sum_subtype (p := P) (univ.filter P) (by simp) g]
    exact (sum_subset (filter_subset _ _) (fun y hy h => hg y fun h' =>
      h (mem_filter.mpr ⟨hy,h'⟩))).symm
  calc
    _ = ∑ x : {x // P x}, ∑ y : {x // P x}, K y.val x.val * f y.val := by
      apply sum_congr rfl
      intro x _
      have off (y : X) (hy : ¬ P y) : K x.val y = 0 :=
        by_contra fun h => hy (closed _ x.property y h)
      rw [restrict (fun y => K x.val y * f y) (fun y hy => by rw [off y hy, zero_mul])]
      exact sum_congr rfl fun y _ => congrArg (· * f y.val) (symm _ x.property _ y.property)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      have off (x : X) (hx : ¬ P x) : K y.val x = 0 :=
        by_contra fun h => hx (closed _ y.property x h)
      rw [← sum_mul, ← restrict (K y.val) off, mass _ y.property, one_mul]

/-- Atom probabilities sum to one for any finite sequence of redraws. -/
theorem rowsum {V C : Type*} [Fintype V] [Fintype C] (q : V → Coupon.Draw C)
    (l : List V) (s : V → C) :
    (∑ t : V → C, average q (fun u => Rare44.ind (u=t)) l s) = 1 := by
  simpa only [average_const, mul_one] using (avg_atoms q l s (fun _ => 1)).symm

end PaperB.Redraw93

#print axioms PaperB.Redraw93.invariant
#print axioms PaperB.Redraw93.rowsum
