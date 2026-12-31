module
public import Empirical96
public import Hold96
public import Target96
public import Select96

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z : Finset V} {m u ℓ d a : ℝ}

/-- The exceptional sites pay once, even when they are not active.
The empirical test is applied only on the unrestricted active sites. -/
private lemma merge_grid {b r z : ℝ} (ha : ∀ x ∉ Z, A x = univ)
    (hu : 0 ≤ u) (hz : (Z.card:ℝ) ≤ z)
    (hr : |∑ x ∈ active s blank \ Z, gridError G blank A Z m u x s| ≤ r)
    (hb : (((active s blank \ Z).filter (low G blank A Z m u s)).card:ℝ) ≤ b) :
    ((marked G blank A Z u s).card:ℝ) ≤ z + b + r + Fintype.card V*exp (-(u/4)) := by
  let R := active s blank \ Z
  have hsub : marked G blank A Z u s ⊆ Z ∪ R.filter (short G blank A u s) := by
    intro x hx
    by_cases hxz : x ∈ Z
    · exact mem_union_left _ hxz
    obtain ⟨hact,hshort⟩ := mem_filter.mp ((mem_union.mp hx).resolve_left hxz)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hact,hxz⟩,hshort⟩)
  have he := count_grid (S := R) (fun x hx => ha x (mem_sdiff.mp hx).2) hu hr
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))).trans
  rw [Nat.cast_add, add_assoc z, add_assoc z]
  exact add_le_add hz (he.trans (add_le_add (add_le_add hb le_rfl)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (exp_pos _).le)))

private lemma u_nonneg (hl : 10^36 ≤ ℓ) (hu : 80*log ℓ ≤ u) : 0 ≤ u :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 80)
    (log_nonneg (by linarith only [hl] : 1 ≤ ℓ))).trans hu

/-- Empirical bound at any grid scale. -/
theorem aggregate_grid (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/(d*ℓ^10))
    (ha : ∀ x ∉ Z, A x = univ) (hu : 80*log ℓ ≤ u) (ha' : 1/(2*ℓ^13) ≤ a)
    (hr : |∑ x ∈ active s blank \ Z, gridError G blank A Z m u x s| ≤ Fintype.card V/ℓ^20)
    (hb : (((active s blank \ Z).filter (low G blank A Z m u s)).card:ℝ) ≤ a*Fintype.card V) :
    ((marked G blank A Z u s).card:ℝ) ≤ 2*a*Fintype.card V :=
  (merge_grid ha (u_nonneg hl hu) hz hr hb).trans (target96_grid hl hd (Nat.cast_nonneg _) hu ha')

/-- Empirical bound for the final cutoff over all centres. -/
theorem aggregate_all (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/(d*ℓ^10))
    (ha : ∀ x ∉ Z, A x = univ) (hu : 80*log ℓ ≤ u)
    (hr : |∑ x ∈ active s blank \ Z, gridError G blank A Z m u x s| ≤ Fintype.card V/ℓ^20)
    (hb : (((active s blank \ Z).filter (low G blank A Z m u s)).card:ℝ) ≤
      ℓ^5*Fintype.card V/d) :
    ((marked G blank A Z u s).card:ℝ) ≤ Fintype.card V/ℓ^16 :=
  (merge_grid ha (u_nonneg hl hu) hz hr hb).trans (target96_all hl hd (Nat.cast_nonneg _) hu)

/-- For one prescribed colour, pay the coupon tail only at its users. -/
theorem aggregate_colour (hl : 10^36 ≤ ℓ) (hd : d = exp ℓ)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/(d*ℓ^10))
    (ha : ∀ x ∉ Z, A x = univ) (hu : 80*log ℓ ≤ u) (i : C)
    (husers : (((active s blank \ Z).filter fun x => s x = i).card:ℝ) ≤
      4*Fintype.card V*ℓ/d)
    (hr : |∑ x ∈ active s blank \ Z, colourError G blank A Z m u i x s| ≤
      Fintype.card V/(d*ℓ^5))
    (hb : (((active s blank \ Z).filter (low G blank A Z m u s)).card:ℝ) ≤
      Fintype.card V/(d*ℓ^6)) :
    (((marked G blank A Z u s).filter fun x => s x = i).card:ℝ) ≤
      Fintype.card V/(d*ℓ^4) := by
  let R := active s blank \ Z
  let U := R.filter fun x => s x = i
  have hsub : (marked G blank A Z u s).filter (fun x => s x = i) ⊆
      Z ∪ U.filter (short G blank A u s) := by
    intro x hx
    by_cases hxz : x ∈ Z
    · exact mem_union_left _ hxz
    obtain ⟨hm,hi⟩ := mem_filter.mp hx
    obtain ⟨hact,hshort⟩ := mem_filter.mp ((mem_union.mp hm).resolve_left hxz)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hact,hxz⟩,hi⟩,hshort⟩)
  have he := count_colour (S := R) (fun x hx => ha x (mem_sdiff.mp hx).2)
    (u_nonneg hl hu) i hr
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply le_trans _ (target96_colour hl hd (Nat.cast_nonneg _) hu)
  rw [add_assoc (↑(Fintype.card V) / (d*ℓ^10)), add_assoc (↑(Fintype.card V) / (d*ℓ^10))]
  exact add_le_add hz (he.trans (add_le_add (add_le_add hb le_rfl)
    (mul_le_mul_of_nonneg_right husers (exp_pos _).le)))

end PaperB.Redraw93

#print axioms PaperB.Redraw93.aggregate_grid
#print axioms PaperB.Redraw93.aggregate_all
#print axioms PaperB.Redraw93.aggregate_colour
