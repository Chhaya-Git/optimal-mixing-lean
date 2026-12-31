module
public import Tail96
public import Colour96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

/-- Short centres whose redraw also predicts a short list must be
controlled by the graph. The other short centres are paid for by the
residual and one coupon tail for each tested site. -/
def low (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m u : ℝ) (s : V → C) (x : V) :=
  short G blank A u s x ∧ meanSize G blank A Z m x s < 2*u

theorem count_grid (ha : ∀ x ∈ S, A x = univ) (hu : 0 ≤ u)
    {r : ℝ} (hr : |∑ x ∈ S, gridError G blank A Z m u x s| ≤ r) :
    ((S.filter (short G blank A u s)).card:ℝ) ≤
      (S.filter (low G blank A Z m u s)).card + r + S.card * exp (-(u/4)) := by
  have h (x : V) (hx : x ∈ S) :
      ind (short G blank A u s x) ≤ ind (low G blank A Z m u s x) +
        (gridError G blank A Z m u x s + exp (-(u/4))) := by
    refine le_trans ?_ (add_le_add_right (grid_indicator (s:=s) (m:=m) (Z:=Z) (ha x hx) hu) _)
    unfold low
    rcases lt_or_ge (meanSize G blank A Z m x s) (2*u) with hb|hb
    · rw [and_iff_left hb]
      exact le_add_of_nonneg_right (ind_nonneg _)
    · rw [and_iff_left hb]
      exact le_add_of_nonneg_left (ind_nonneg _)
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hm := hs.trans (add_le_add_right (add_le_add_left (le_trans (le_abs_self _) hr) _) _)
  unfold ind at hm
  rw [sum_boole,sum_boole,← add_assoc] at hm
  exact hm

theorem count_colour (ha : ∀ x ∈ S, A x = univ) (hu : 0 ≤ u) (i : C)
    {r : ℝ} (hr : |∑ x ∈ S, colourError G blank A Z m u i x s| ≤ r) :
    (((S.filter (fun x => s x = i)).filter (short G blank A u s)).card:ℝ) ≤
      (S.filter (low G blank A Z m u s)).card + r +
        (S.filter (fun x => s x = i)).card * exp (-(u/4)) := by
  let U := S.filter fun x => s x = i
  have hh : |∑ x ∈ U, gridError G blank A Z m u x s| ≤ r := by
    simpa only [U,sum_filter,colourError,ind,mul_ite,mul_one,mul_zero] using hr
  refine le_trans (count_grid (S:=U) (fun x hx => ha x (mem_filter.mp hx).1) hu hh)
    (add_le_add_left (add_le_add_left (Nat.cast_le.mpr (card_le_card ?_)) _) _)
  exact filter_subset_filter _ (filter_subset _ _)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.count_grid
#print axioms PaperB.Redraw93.count_colour
