module
public import Apply98
public import Place98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

variable [Fintype V] [DecidableEq C] {Z : Finset V} {z : V → C}

/-- Blanks and singleton prescriptions stay fixed throughout the search. -/
theorem pins98 (h : Reach G blank A s z) (hs : Admissible G blank A s)
    (hfix : ∀ x ∈ Z, A x = {s x}) :
    ∀ x ∉ active s blank \ Z, z x = s x := by
  intro x hx
  by_cases hb : s x = blank
  · exact ((h.blank_eq x).mpr hb).trans hb.symm
  have hxZ : x ∈ Z := by
    by_contra hnx
    exact hx (mem_sdiff.mpr ⟨mem_active.mpr hb,hnx⟩)
  have hx' := (h.valid hs).allowed x (mt (h.blank_eq x).mp hb)
  rw [hfix x hxZ] at hx'
  exact mem_singleton.mp hx'

/-- The exterior may contain many blanks. Only distinct colours used
on neighbours in the pinned set contribute to the additional loss. -/
theorem outside98 (h : ∀ y ∉ active s blank \ Z, z y = s y)
    {x : V} (hban : (((G.nb x ∩ Z).image s).card:ℝ) ≤ ℓ) :
    (((G.nb x \ (active s blank \ Z)).image z).card:ℝ) ≤ 1+ℓ := by
  have he : (G.nb x \ (active s blank \ Z)).image z ⊆
      insert blank ((G.nb x ∩ Z).image s) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨hyx,hyn⟩ := mem_sdiff.mp hy
    rw [h y hyn]
    by_cases hb : s y = blank
    · exact mem_insert.mpr (Or.inl hb)
    have hyZ : y ∈ Z := by
      by_contra hn
      exact hyn (mem_sdiff.mpr ⟨mem_active.mpr hb,hn⟩)
    exact mem_insert_of_mem (mem_image_of_mem s (mem_inter.mpr ⟨hyx,hyZ⟩))
  have hcard := (card_le_card he).trans (card_insert_le blank _)
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  linarith

end PaperB.Clear97
#print axioms PaperB.Clear97.pins98
#print axioms PaperB.Clear97.outside98
