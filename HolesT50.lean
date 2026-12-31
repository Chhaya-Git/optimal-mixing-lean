module
public import EdgesT50

@[expose] public section

/-! For each centre and colour, the unexposed edges to the
corresponding colour class. Each edge enters at most two tests. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace HolesT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50 EdgesT50 MissT50

variable [Fintype V]

def bucket (σ : V → C) (T : Finset V) (i : C) := T.filter fun y => σ y = i

def holes (σ : V → C) (T : Finset V) (k : V × C) :=
  ((bucket σ T k.2).erase k.1).image (key k.1)

variable {σ : V → C} {T W : Finset V} {v : V} {i : C} {s : Sample V}

lemma miss_iff : miss (holes σ T (v,i)) s ↔
    ∀ y ∈ (graph s).nb v, y ∈ T → i ≠ σ y := by
  constructor
  · intro h y hy ht he
    have ha : key v y ∈ holes σ T (v,i) := mem_image.mpr ⟨y,
      mem_erase.mpr ⟨(edge.mp hy).1,mem_filter.mpr ⟨ht,he.symm⟩⟩,rfl⟩
    have hm := h _ ha
    rw [(edge.mp hy).2] at hm
    contradiction
  intro h e he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨ht,he⟩ := mem_filter.mp hy
  change s (key v y) = false
  cases h₀ : s (key v y) with
  | false => rfl
  | true => exact (h y (edge.mpr ⟨hne,h₀⟩) ht he.symm).elim

lemma sparse (σ : V → C) (T : Finset V) (A : Finset (V × C)) :
    LaplaceT50.Sparse A (keys T).toList (holes σ T) := by
  intro e _
  refine ⟨(e.1,σ e.2),(e.2,σ e.1),?_⟩
  rintro ⟨v,i⟩ _ h₁ h₂ he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  have hc : σ y = i := (mem_filter.mp (mem_erase.mp hy).2).2
  change (v,i) ≠ ((key v y).1,σ (key v y).2) at h₁
  change (v,i) ≠ ((key v y).2,σ (key v y).1) at h₂
  rcases form v y with hu|hu
  · exact h₁ (by rw [hu,hc.symm])
  exact h₂ (by rw [hu,hc.symm])

lemma inside (σ : V → C) (h : W ⊆ T) (A : Finset C) :
    ∀ i ∈ W ×ˢ A, ∀ e ∈ holes σ T i, e ∈ (keys T).toList := by
  rintro ⟨v,i⟩ hi e he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact mem_toList.mpr (EdgesT50.mem.mpr
    ⟨h (mem_product.mp hi).1,(mem_filter.mp hy).1,Ne.symm hne⟩)

end HolesT50
#print axioms HolesT50.miss_iff
#print axioms HolesT50.sparse
#print axioms HolesT50.inside
