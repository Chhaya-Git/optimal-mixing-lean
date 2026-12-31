module
public import InsertBN50
public import Simple50Replay

@[expose] public section

/-! Delete one endpoint per monochromatic pair and give the deleted vertices new colours. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 RangeF50 PaperB TargetBB50
namespace RepairBN50
set_option maxHeartbeats 1900000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {G : Network V}
    {S T : Finset V} {n d m k q : ℕ} {ℓ : ℝ}

open DefectBJ50 GraphBM50 EdgeBL50

def removed (e : Deals V d m) (g : V → I) :=
  (bad e g).image (fun j => source e (j,false))

omit [Fintype I] in
lemma outside (e : Deals V d m) (g : V → I)
    (hs : Simple (source e) univ) :
    PartialZ50.proper (network (source e)) (removed e g)ᶜ g := by
  intro x hx y hy hz he
  obtain ⟨⟨j,b⟩,rfl,rfl⟩ := (EdgeBL50.adjacent hs).mp hy
  cases b
  · exact mem_compl.mp hx (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
  exact mem_compl.mp hz (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm⟩,rfl⟩)

theorem repair [Nonempty I] (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hI : Fintype.card I ≤ PaletteBK50.count (Fintype.card C))
    (e : Deals V d m) (hs : Simple (source e) univ)
    (spec : Centred45.residual (network (source e)) d)
    (hz : (defects I e:ℝ) ≤ Fintype.card V/ℓ^13) : Small (network (source e)) C := by
  obtain ⟨g,hg⟩ := obtain_min I e
  have he : (removed e g).card ≤ defects I e := card_image_le.trans_eq hg.symm
  exact InsertBN50.insert H spec ((Nat.cast_le.mpr he).trans hz) hI g (outside e g hs)

end RepairBN50
#print axioms RepairBN50.repair
