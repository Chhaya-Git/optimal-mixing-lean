module
public import Failure44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Mask45: the miss probabilities at the root as an explicit product

`Xm L m A s g i` equals the product over `y ∈ A` of `1 - vec y i` on `rootSet`, where
`vec y` is the uniform law on the actual list at `y`, or `0` at a skipped site.  A colour of
`rootSet` is never the old colour of a skipped child, so skipped children do not block it. -/

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind ind_pos ind_neg ind_nonneg)

namespace Mask45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (m : ℕ)

/-- The draw vector at `y`: uniform on the actual list, `0` at a skipped site. -/
def vec (s : LState G L) (y : V) (i : C) : ℝ :=
  if skip L m s y then 0 else ind (i ∈ act L s y) / ((act L s y).card : ℝ)

theorem vec_eq {s t : LState G L} {y : V} (he : act L s y = act L t y) (i : C) :
    vec L m s y i = vec L m t y i := by
  have hs : skip L m s y ↔ skip L m t y := by
    unfold skip; rw [he]
  unfold vec
  rw [he]
  by_cases h : skip L m s y
  · rw [if_pos h, if_pos (hs.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hs.mpr h'))]

/-- On `rootSet`, the uniform draw on the effective list at `y ∈ A` gives `i` the mass `vec`. -/
lemma unif_p {A : Finset V} {s : LState G L} {g : V} {i : C}
    (hi : i ∈ rootSet L m A s g) {y : V} (hy : y ∈ A) :
    (Draw44.unif (eff L m s y) (Draw44.eff_nonempty L m s y)).p i = vec L m s y i := by
  show (if i ∈ eff L m s y then 1 / ((eff L m s y).card : ℝ) else 0) = vec L m s y i
  by_cases hsk : skip L m s y
  · have hne : i ≠ s.1.val y :=
      ((mem_rootSet L m).mp hi).2.2 y ((mem_skips L m).mpr ⟨hy, hsk⟩)
    rw [eff_of_skip L m hsk, if_neg (by rw [mem_singleton]; exact hne)]
    simp only [vec, if_pos hsk]
  · rw [eff_of_not_skip L m hsk]
    simp only [vec, if_neg hsk, ind]
    split_ifs <;> simp

lemma miss_qs (A : Finset V) (s : LState G L) (i : C) :
    Coupon.miss (qs L m A s) i =
      ∏ y ∈ A, (1 - (Draw44.unif (eff L m s y) (Draw44.eff_nonempty L m s y)).p i) := by
  unfold Coupon.miss qs
  rw [List.map_map]
  exact Finset.prod_map_toList A _

theorem mask (A : Finset V) (s : LState G L) (g : V) (i : C) :
    Xm L m A s g i = if i ∈ rootSet L m A s g then ∏ y : ↥A, (1 - vec L m s y.1 i) else 0 := by
  unfold Xm
  by_cases hi : i ∈ rootSet L m A s g
  · rw [if_pos hi, if_pos hi, miss_qs, Finset.prod_coe_sort A (fun y => 1 - vec L m s y i)]
    exact prod_congr rfl fun y hy => by rw [unif_p L m hi hy]
  · rw [if_neg hi, if_neg hi]

theorem budget (A : Finset V) (s : LState G L) (g : V) :
    (((univ \ rootSet L m A s g).card : ℕ) : ℝ) ≤
      ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + ∑ y : ↥A, ind (skip L m s y.1) := by
  have hsk : ∑ y : ↥A, ind (skip L m s y.1) = ((skips L m A s).card : ℝ) := by
    rw [Finset.sum_coe_sort A (fun y => ind (skip L m s y)), skips, card_filter]
    push_cast
    exact sum_congr rfl fun y _ => by unfold ind; split_ifs <;> simp
  rw [hsk]
  have h1 := card_rootSet L m (A := A) s g
  have h2 := card_sdiff_add_card_eq_card (subset_univ (rootSet L m A s g))
  have h3 := card_sdiff_add_card_eq_card (subset_univ (L g))
  have h : (univ \ rootSet L m A s g).card ≤
      (univ \ L g).card + (G.nb g \ A).card + (skips L m A s).card := by omega
  exact_mod_cast h

end Mask45

#print axioms Mask45.vec_eq
#print axioms Mask45.mask
#print axioms Mask45.budget
