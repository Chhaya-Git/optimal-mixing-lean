module
public import DriftT50

@[expose] public section

/-! Coordinates for unordered pairs and the resulting simple graph.
Only one orientation of each pair is exposed. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace EdgesT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50

variable [Fintype V]

def key (v y : V) : V × V :=
  if Fintype.equivFin V v ≤ Fintype.equivFin V y then (v,y) else (y,v)

lemma sym (v y : V) : key v y = key y v := by
  unfold key
  split_ifs with h h'
  · rw [(Fintype.equivFin V).injective (le_antisymm h h')]
  · rfl
  · rfl
  rename_i hn
  exact False.elim (hn (le_of_not_ge h))

lemma form (v y : V) : key v y = (v,y) ∨ key v y = (y,v) := by
  unfold key
  split_ifs <;> simp

lemma inj (v : V) : Function.Injective (key v) := by
  intro x y h
  rcases form v x with he|he <;> rcases form v y with hu|hu <;>
    rw [he,hu] at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h₁,h₂⟩ := h <;> grind

def keys (T : Finset V) : Finset (V × V) :=
  ((T ×ˢ T).filter fun e => e.1 ≠ e.2).image (fun e => key e.1 e.2)

lemma mem {T : Finset V} {v y : V} :
    key v y ∈ keys T ↔ v ∈ T ∧ y ∈ T ∧ v ≠ y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,hu⟩ := mem_image.mp h
    simp only [mem_filter,mem_product] at he
    change key a b = key v y at hu
    rcases form a b with ha|ha <;> rcases form v y with hv|hv <;>
      rw [ha,hv] at hu <;> simp only [Prod.mk.injEq] at hu <;> grind
  rintro ⟨hv,hy,hne⟩
  exact mem_image.mpr ⟨(v,y),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hy⟩,hne⟩,rfl⟩

lemma subset (T : Finset V) : keys T ⊆ keys univ := by
  intro e he
  obtain ⟨⟨v,y⟩,hx,rfl⟩ := mem_image.mp he
  exact mem.mpr ⟨mem_univ _,mem_univ _,(mem_filter.mp hx).2⟩

abbrev Sample (V : Type*) := Bits (V × V)

def graph (s : Sample V) : Network V where
  nb v := univ.filter fun y => y ≠ v ∧ s (key v y) = true
  loopless v := by simp
  sym v y := by simp [ne_comm,sym v y]

lemma edge {v y : V} {s : Sample V} :
    y ∈ (graph s).nb v ↔ y ≠ v ∧ s (key v y) = true := by simp [graph]

end EdgesT50
#print axioms EdgesT50.mem
#print axioms EdgesT50.edge
