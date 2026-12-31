module
public import ExposeT50
public import Free45

@[expose] public section

/-! Restrict the exposed graph to the active set. The sampling law
remains on the full ambient space, so internal bits must agree there. -/
noncomputable section
open scoped Classical
namespace PaperB.Masked96
open Finset EdgesT50 ExposeT50 HolesT50 MissT50

variable {V C : Type*} [Fintype V] {S T : Finset V} {s t : Sample V} {v : V}

def mask (S : Finset V) (s : Sample V) : Sample V :=
  fun e => if e ∈ keys S then s e else false

theorem same_mask (S : Finset V) (h : same T s t) :
    same T (mask S s) (mask S t) := by
  intro e he
  simp only [mask, h e he]

theorem mask_bit (h : T ⊆ S) (s : Sample V) {e : V × V} (he : e ∈ keys T) :
    mask S s e = s e := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he
  obtain ⟨hab,hne⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact ite_eq_left (EdgesT50.mem.mpr ⟨h ha,h hb,hne⟩)

theorem hole_bit (h : T ⊆ S) (hv : v ∈ T) (s : Sample V) (σ : V → C) (i : C)
    {e : V × V} (he : e ∈ holes σ T (v,i)) : mask S s e = s e := by
  apply mask_bit h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact EdgesT50.mem.mpr ⟨hv,(mem_filter.mp hy).1,Ne.symm hne⟩

theorem miss_mask (h : T ⊆ S) (hv : v ∈ T) (s : Sample V) (σ : V → C) (i : C) :
    miss (holes σ T (v,i)) (mask S s) ↔ miss (holes σ T (v,i)) s := by
  unfold miss
  exact forall_congr' fun e => forall_congr' fun he => by rw [hole_bit h hv s σ i he]

theorem mask_edge (S : Finset V) (s : Sample V) (x y : V) :
    y ∈ (graph (mask S s)).nb x ↔ x ∈ S ∧ y ∈ S ∧ y ∈ (graph s).nb x := by
  rw [edge,edge]
  simp only [mask, EdgesT50.mem]
  split <;> grind

theorem mask_graph (S : Finset V) (s : Sample V) :
    graph (mask S s) = Free45.cut (graph s) Sᶜ := by
  have ext {G H : Network V} (h : ∀ x, G.nb x = H.nb x) : G = H := by
    cases G
    cases H
    simp only [Network.mk.injEq]
    exact funext h
  apply ext
  intro x
  ext y
  simp [mask_edge, Free45.mem_cut]

end PaperB.Masked96
#print axioms PaperB.Masked96.same_mask
#print axioms PaperB.Masked96.mask_bit
#print axioms PaperB.Masked96.hole_bit
#print axioms PaperB.Masked96.miss_mask
#print axioms PaperB.Masked96.mask_edge
#print axioms PaperB.Masked96.mask_graph
