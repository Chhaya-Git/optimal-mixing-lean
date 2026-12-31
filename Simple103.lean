module
public import GeometryG50

@[expose] public section

/-! Local geometry for the first redraw. Each endpoint removed because
of an edge internal to the neighbourhood contributes at least one to
the sum of internal degrees. This proof uses only the incidence half
of GeometryG50.simple and permits arbitrary finite neighbourhoods. -/
noncomputable section
open scoped Classical
open Finset PaperB
namespace BandSimple103
variable {V : Type*}

theorem cost_self (G : Network V) (g x : V) (hs : GeometryG50.simple G) :
    (G.nb g \ Shape45.S G g g x).card ≤ 3 := by
  let A := (G.nb g).filter fun y => (G.nb y ∩ G.nb g).Nonempty
  have hA : A.card ≤ G.incid (G.nb g) := by
    calc
      _ = ∑ _y ∈ A, (1:ℕ) := by simp
      _ ≤ ∑ y ∈ A, (G.nb y ∩ G.nb g).card :=
        sum_le_sum fun _ hy => card_pos.mpr (mem_filter.mp hy).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hsub : G.nb g \ Shape45.S G g g x ⊆ insert x A := by
    intro y hy
    obtain ⟨hyg,hn⟩ := mem_sdiff.mp hy
    by_cases he : y = x
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert_of_mem (mem_filter.mpr ⟨hyg,?_⟩)
    by_contra h
    exact hn (mem_filter.mpr ⟨hyg,fun e => G.loopless g (e ▸ hyg),he,
      fun z hz hz' => h ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩⟩)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (hA.trans (hs.1 g)) 1))

theorem cost (G : Network V) (g p x : V) (hs : GeometryG50.simple G) :
    (G.nb g \ Shape45.S G g p x).card ≤ 4 := by
  have hsub : G.nb g \ Shape45.S G g p x ⊆ insert p (G.nb g \ Shape45.S G g g x) := by
    intro y hy
    obtain ⟨hyg,hn⟩ := mem_sdiff.mp hy
    by_cases he : y = p
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyg,fun h =>
      hn (mem_filter.mpr ⟨hyg,he,(mem_filter.mp h).2.2⟩)⟩)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (cost_self G g x hs) 1))

theorem sub {G H : Network V} (h : ∀ x, H.nb x ⊆ G.nb x) (hs : GeometryG50.simple G) :
    GeometryG50.simple H := by
  constructor
  · intro g
    refine le_trans ?_ ((G.incid_mono (h g)).trans (hs.1 g))
    exact sum_le_sum fun x _ =>
      card_le_card (inter_subset_inter (h x) (Subset.refl _))
  · intro g x hx
    exact (card_le_card (inter_subset_inter (h g) (h x))).trans (hs.2 g x hx)

end BandSimple103
#print axioms BandSimple103.cost_self
#print axioms BandSimple103.cost
#print axioms BandSimple103.sub
