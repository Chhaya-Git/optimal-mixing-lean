module
public import Gain93

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

variable {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {G : Network V} {ℓ B a : ℝ}

/-- The probability that the redraws leave some alternative active
colour available at x, among all colours except blank and c x. -/
def Lists.chance (D : Lists c F) (G : Network V) (blank : C)
    (hl : 2 ≤ ℓ) (R : V → Finset V) (x : V) :=
  1-Coupon.run (Coupon.small 0) ((R x).toList.map (D.draw hl))
    (candidates G c blank (R x) x)

/-- The small-f part of the redraw estimate, for independent draws on R.
Here a = f n. It suffices to sum over the currently blocked centres. -/
theorem Lists.boost (D : Lists c F) (blank : C) (Z : Finset V)
    (hl : 2 ≤ ℓ) (R : V → Finset V) (hr : ∀ x, R x ⊆ G.nb x)
    (h : UpperX50.Upper G ℓ 1024)
    (hm : ∀ i, ∑ y, D.weight y i ≤ 5*Fintype.card V*ℓ/exp ℓ)
    (ha : (F.card:ℝ) ≤ a) (hb : 4 ≤ hitRate*B)
    (ho : (∑ x, ((omitted G F (R x) x).card:ℝ)) ≤ a)
    (hc : B*ℓ*a < releaseCount G c blank F Z ℓ) :
    2*a < ∑ x ∈ blockedSites c blank F Z, D.chance G blank hl R x := by
  let u := fun x => (released G c F (required c blank) x:ℝ)
  let v := fun x => ((D.usable G blank (R x) x ℓ 2055).card:ℝ)
  have hv (x : V) : v x ≤ u x := Nat.cast_le.mpr (D.usable_le blank x (hr x))
  refine increase _ u v _ hl ((Nat.cast_nonneg _).trans ha) hb hc ?_
    (fun x _ => hv x) (fun x _ => (D.released_bounds blank hl (hr x) 2055).1)
  have hl' : 0 < ℓ := by linarith
  have hu := D.loss_sum blank R h hl' hm
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sub_nonneg.mpr (hv x)))
  rw [two_mul]
  exact hu.trans (add_le_add ha ho)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Lists.boost
