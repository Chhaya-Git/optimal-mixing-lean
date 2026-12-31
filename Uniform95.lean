module
public import Experiment95

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

private def listDraw (L : Finset C) (hL : L.Nonempty) : Coupon.Draw C where
  p i := if i ∈ L then 1/(L.card : ℝ) else 0
  pos i := by split <;> positivity
  total := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ L) = L by ext; simp,
      sum_const, nsmul_eq_mul, mul_one_div, div_self (Nat.cast_ne_zero.mpr (card_pos.mpr hL).ne')]

/-- Redraw a site uniformly from the entire current legal list. -/
def fullRule (G : Network V) (blank : C) (A : V → Finset C) : Rule G blank A where
  draw s y := listDraw ((actual G blank A s).legal y) ⟨_, (actual G blank A s).current y⟩
  legal s y i h := by
    by_contra hn
    exact h (by simp [listDraw, hn])
  symmetric s t y _ _ he := by
    have hs := (actual G blank A s).current y
    have ht := (actual G blank A t).current y
    rw [he] at hs
    simp only [listDraw, he, hs, ht, ite_true]

/-- Only flexible sites take part in the experiment. At every other
site the original colour remains unchanged. -/
def oneMean (G : Network V) (blank : C) (A : V → Finset C) (s : V → C)
    (x : V) (i : C) : ℝ :=
  if x ∈ flexible G blank A s then (actual G blank A s).weight x i
  else Rare44.ind (s x = i)

theorem mean_eq (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) (i : C) :
    average ((fullRule G blank A).draw s) (fun u => Rare44.ind (u x = i))
      (sites G blank A {x} s).toList s = oneMean G blank A s x i := by
  by_cases hx : x ∈ flexible G blank A s
  · have he : sites G blank A {x} s = {x} := by
      ext y
      simp [sites]
      rintro rfl
      exact hx
    rw [he, toList_singleton, average]
    simp only [average, Function.update_self, Rare44.ind, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    simp [oneMean, hx, Lists.weight, fullRule, listDraw]
  · have he : sites G blank A {x} s = ∅ := by
      ext y
      simp [sites]
      rintro rfl
      exact hx
    simp [he, average, oneMean, hx]

theorem weight_le_mean (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) (i : C) :
    (actual G blank A s).weight x i ≤ oneMean G blank A s x i := by
  unfold oneMean
  split
  · exact le_rfl
  · rename_i hx
    simpa [Lists.weight, hx] using Rare44.ind_nonneg (s x = i)

end PaperB.Redraw93

#print axioms PaperB.Redraw93.fullRule
#print axioms PaperB.Redraw93.mean_eq
#print axioms PaperB.Redraw93.weight_le_mean
