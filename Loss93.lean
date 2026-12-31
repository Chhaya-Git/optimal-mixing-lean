module
public import Local93
public import Columns93

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

variable {V C : Type*} [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {G : Network V} {ℓ : ℝ}

/-- Omitted flexible neighbours. Only these sites can cost us a test
in addition to the colours with high load. -/
def omitted (G : Network V) (F R : Finset V) (x : V) :=
  (G.nb x ∩ F) \ R

theorem Lists.loss (D : Lists c F) (blank : C) (x : V) (R : Finset V) :
    released G c F (required c blank) x ≤
      (D.usable G blank R x ℓ 2055).card +
        ((D.over G ℓ x).card + (omitted G F R x).card) := by
  let A := D.usable G blank R x ℓ 2055
  let B := D.over G ℓ x
  let H := omitted G F R x
  have hj :
      ((required c blank x).filter fun i => neighbourCount G c x i = 1 ∧
        neighbourFlexible G c F x i = 1) ⊆ A ∪ (B ∪ H.image c) := by
    intro i hi
    obtain ⟨hi,hn,hf⟩ := mem_filter.mp hi
    by_cases hL : D.load G x i ≤ 2055*ℓ
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((G.nb x).filter fun z =>
        c z = i ∧ z ∈ F).card by rw [show ((G.nb x).filter fun z =>
        c z = i ∧ z ∈ F).card = 1 from hf]; exact Nat.one_pos)
      obtain ⟨hy,he,hfy⟩ := mem_filter.mp hy
      by_cases hr : y ∈ R
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hn,⟨y,hr,he,hfy⟩,hL⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy,hfy⟩,hr⟩,he⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hL⟩))
  exact (card_le_card hj).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))

theorem Lists.usable_le (D : Lists c F) (blank : C) (x : V) {R : Finset V}
    (hr : R ⊆ G.nb x) :
    (D.usable G blank R x ℓ 2055).card ≤ released G c F (required c blank) x := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn,⟨y,hy,he,hf⟩,_⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,hn,?_⟩
  apply card_eq_one.mpr
  refine ⟨y,?_⟩
  ext z
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hz,hz',_⟩
    exact sole_user hn (hr hy) he z hz hz'
  · rintro rfl
    exact ⟨hr hy,he,hf⟩

variable [Fintype V] [Nonempty V]

theorem Lists.loss_sum (D : Lists c F) (blank : C) (R : V → Finset V)
    (h : UpperX50.Upper G ℓ 1024) (hl : 0 < ℓ)
    (hm : ∀ i, ∑ y, D.weight y i ≤ 5*Fintype.card V*ℓ/exp ℓ) :
    (∑ x, ((released G c F (required c blank) x:ℝ) -
      (D.usable G blank (R x) x ℓ 2055).card)) ≤
      F.card + ∑ x, ((omitted G F (R x) x).card:ℝ) := by
  apply le_trans _ (add_le_add (D.over_count h hl hm) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [sub_le_iff_le_add']
  exact_mod_cast D.loss (G:=G) (ℓ:=ℓ) blank x (R x)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Lists.loss
#print axioms PaperB.Redraw93.Lists.loss_sum
