module
public import State94
public import Large93

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

/-- Outside Z the current list length is one plus the number of missing
alternatives. A large set of short lists therefore triggers the first test. -/
theorem short_flag {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (G : Network V) (blank : C) (A : V → Finset C) (c : V → C) (Z : Finset V)
    (hA : ∀ x ∉ Z, A x = univ) {b ℓ : ℝ} (hb : b ≤ ℓ)
    (hz : (Z.card:ℝ) ≤ (Fintype.card V:ℝ)/10000)
    (hs : 2*(Fintype.card V:ℝ)/1000 <
      ((active c blank).filter (fun x => (size G blank A c x:ℝ) < b)).card) :
    (Fintype.card V:ℝ)/1000 ≤
      ((univ.filter fun x => (Tables92.missing G c blank x:ℝ) ≤ ℓ).card:ℝ) := by
  let S := (active c blank).filter (fun x => (size G blank A c x:ℝ) < b)
  let T := univ.filter (fun x => (Tables92.missing G c blank x:ℝ) ≤ ℓ)
  have hsub : S ⊆ Z ∪ T := by
    intro x hx
    by_cases hz' : x ∈ Z
    · exact mem_union_left _ hz'
    have h := (mem_filter.mp hx).2
    rw [full_size G blank A c x (hA x hz'), Nat.cast_add, Nat.cast_one] at h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, by linarith only [h,hb]⟩)
  have hcard : (S.card:ℝ) ≤ (Z.card:ℝ) + T.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le Z T)
  change 2*(Fintype.card V:ℝ)/1000 < (S.card:ℝ) at hs
  change (Fintype.card V:ℝ)/1000 ≤ (T.card:ℝ)
  linarith only [hs, hz, hcard, Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

/-- The low-count event for the redraw covers short resulting lists. -/
theorem large_low {V C : Type*} [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {ℓ : ℝ} (D : Lists c F)
    (G : Network V) (blank : C) (A : V → Finset C) (hl : 2 ≤ ℓ)
    (x : V) (h : A x = univ) {a b : ℝ} (hb : b ≤ releaseRate*a/4*ℓ) :
    D.kernel G hl x (fun s => Rare44.ind ((size G blank A s x:ℝ) < b)) ≤
      D.low G blank hl (retained G F) a x := by
  rw [Lists.low, ← D.kernel_eq G blank hl x]
  apply average_mono
  intro s
  simp only [size, alternatives, h, inter_univ, Nat.cast_add, Nat.cast_one,
    Rare44.ind, Coupon.small]
  split_ifs <;> linarith

end PaperB.Redraw93
#print axioms PaperB.Redraw93.short_flag
#print axioms PaperB.Redraw93.large_low
