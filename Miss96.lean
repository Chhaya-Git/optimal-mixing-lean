module
public import Grid95
public import Coupons38

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

/-- The neighbours actually redrawn at x. Sites with a single choice
are left fixed. -/
def chosen (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (x : V) (s : V → C) :=
  sites G blank A (pick G blank A Z m (Shape45.S G x x x) s) s

def draws (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (x : V) (s : V → C) :=
  (chosen G blank A Z m x s).toList.map ((fullRule G blank A).draw s)

def possible (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (x : V) (s : V → C) :=
  candidates G s blank (chosen G blank A Z m x s) x

theorem chosen_sub : chosen G blank A Z m x s ⊆ G.nb x :=
  fun _ hy => Shape45.S_sub G x x x (mem_filter.mp (mem_inter.mp hy).1).1

theorem grid_coupon (g : Finset C → ℝ) :
    grid G blank A Z m x s (fun t => g (candidates G t blank ∅ x)) =
      Coupon.run g (draws G blank A Z m x s) (possible G blank A Z m x s) := by
  let J := chosen G blank A Z m x s
  have h (y : V) (hy : y ∈ J.toList) : y ∈ G.nb x := chosen_sub (mem_toList.mp hy)
  have he := interpret ((fullRule G blank A).draw s) blank g J.toList s (nodup_toList J) h
  rw [toList_toFinset] at he
  exact he

/-- A centre without a personal ban has one certain colour and one
further colour for each surviving candidate. -/
theorem grid_mean (ha : A x = univ) :
    meanSize G blank A Z m x s =
      1 + ∑ i ∈ possible G blank A Z m x s, Coupon.miss (draws G blank A Z m x s) i := by
  have h (t : V → C) : (size G blank A t x : ℝ) =
      ((candidates G t blank ∅ x).card:ℝ) - (-1) := by
    simp [size,alternatives,ha]
  rw [← Coupon.mean, ← grid_coupon]
  unfold meanSize grid Rule.expect
  simp only [h]
  rw [average_sub _ _ _ (fun t => ((candidates G t blank ∅ x).card:ℝ)) (fun _ => -1),
    average_const]
  ring

end PaperB.Redraw93
#print axioms PaperB.Redraw93.grid_coupon
#print axioms PaperB.Redraw93.grid_mean
