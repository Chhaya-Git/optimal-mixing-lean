module
public import Miss96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

/-- Mark the immovable sites and all active sites below the cutoff. -/
def marked (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (s : V → C) := Z ∪ (active s blank).filter (short G blank A m s)

omit [Fintype V] in
private theorem member_shape (hi : Independent44.Indep G (G.nb x)) {y : V}
    (hy : y ∈ G.nb x) : y ∈ Shape45.S G x x x := by
  have hne : y ≠ x := fun he => G.loopless x (he ▸ hy)
  exact mem_filter.mpr ⟨hy,hne,hne,hi y hy⟩

omit [Fintype V] in
private theorem member_possible {R : Finset V} {i : C}
    (h : i ∈ required s blank x) (he : ∀ y ∈ G.nb x, y ∉ R → s y ≠ i) :
    i ∈ candidates G s blank R x := mem_filter.mpr ⟨h,he⟩

theorem chosen_of (hi : Independent44.Indep G (G.nb x)) (hm : 2 ≤ m)
    {y : V} (hy : y ∈ G.nb x) (hb : s y ≠ blank)
    (ho : y ∉ marked G blank A Z m s) : y ∈ chosen G blank A Z m x s := by
  have hg := member_shape hi hy
  have hz : y ∉ Z := fun h => ho (mem_union_left _ h)
  have hsize : m ≤ (size G blank A s y:ℝ) := le_of_not_gt
    fun h => ho (mem_union_right _ (mem_filter.mpr ⟨mem_active.mpr hb,h⟩))
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨hg,hz,hb,hsize⟩,?_⟩
  rw [flex_card,actual_size]
  exact ⟨hb,by exact_mod_cast hm.trans hsize⟩

/-- At a centre on no triangle, at most one colour per marked neighbour,
the exterior symbol and the current colour need be excluded. -/
theorem possible_room (hi : Independent44.Indep G (G.nb x)) (hm : 2 ≤ m) :
    Fintype.card C ≤ (possible G blank A Z m x s).card +
      (G.nb x ∩ marked G blank A Z m s).card + 2 := by
  let L := possible G blank A Z m x s
  let M := G.nb x ∩ marked G blank A Z m s
  have hsub : (univ : Finset C) ⊆ insert blank (insert (s x) (L ∪ M.image s)) := by
    intro i _
    by_cases hb : i = blank
    · exact mem_insert.mpr (Or.inl hb)
    by_cases hc : i = s x
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hc))
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    by_cases he : i ∈ M.image s
    · exact mem_union_right _ he
    apply mem_union_left
    apply member_possible
    · simp [required,hb,hc]
    · intro y hy ho hcol
      have hyb : s y ≠ blank := by rw [hcol]; exact hb
      exact ho (chosen_of hi hm hy hyb (fun hh =>
        he (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,hh⟩,hcol⟩)))
  have hk := card_le_card hsub
  rw [card_univ] at hk
  have h₁ := card_insert_le blank (insert (s x) (L ∪ M.image s))
  have h₂ := card_insert_le (s x) (L ∪ M.image s)
  have h₃ := card_union_le L (M.image s)
  have h₄ : (M.image s).card ≤ M.card := card_image_le
  change Fintype.card C ≤ L.card + M.card + 2
  omega

end PaperB.Redraw93
#print axioms PaperB.Redraw93.chosen_of
#print axioms PaperB.Redraw93.possible_room
