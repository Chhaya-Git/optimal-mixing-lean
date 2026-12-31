module
public import DegreeY50

@[expose] public section

/-! Move one edge away from a vertex of larger degree. The
eligible counts in the two directions differ by the degree gap. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace SwitchY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 DegreeY50 EdgesT50

def eligible (D : Links V) (a b : V) :=
  (((graphOf D).nb a) \ ((graphOf D).nb b)).erase b

def shift (D : Links V) (a b y : V) :=
  insert (key b y) (D.erase (key a y))

variable {D : Links V}

lemma gap (D : Links V) (a b : V) :
    (eligible D a b).card + deg D b = (eligible D b a).card + deg D a := by
  let G := graphOf D
  have h₁ := card_sdiff_add_card_inter (G.nb a) (G.nb b)
  have h₂ := card_sdiff_add_card_inter (G.nb b) (G.nb a)
  rw [inter_comm] at h₂
  change ((G.nb a \ G.nb b).erase b).card + (G.nb b).card =
    ((G.nb b \ G.nb a).erase a).card + (G.nb a).card
  by_cases h : b ∈ G.nb a
  · have ha := card_erase_add_one (mem_sdiff.mpr ⟨h,G.loopless b⟩)
    have hb := card_erase_add_one (mem_sdiff.mpr ⟨(G.sym a b).mp h,G.loopless a⟩)
    omega
  have ha : b ∉ G.nb a \ G.nb b := fun ht => h (mem_sdiff.mp ht).1
  have hb : a ∉ G.nb b \ G.nb a := fun ht => h ((G.sym a b).mpr (mem_sdiff.mp ht).1)
  rw [erase_eq_of_notMem ha,erase_eq_of_notMem hb]
  omega

lemma criteria : y ∈ eligible D a b ↔
    a ≠ y ∧ b ≠ y ∧ key a y ∈ D ∧ key b y ∉ D := by
  simp only [eligible,mem_erase,mem_sdiff,edgeOf]
  grind

variable (hy : y ∈ eligible D a b)
include hy

lemma different : key a y ≠ key b y :=
  fun he => (criteria.mp hy).2.2.2 (he ▸ (criteria.mp hy).2.2.1)

lemma valid (h : D ⊆ GraphY50.all V) : shift D a b y ⊆ GraphY50.all V :=
  insert_subset (GraphY50.mem.mpr (criteria.mp hy).2.1) ((erase_subset _ _).trans h)

lemma back : y ∈ eligible (shift D a b y) b a := by
  obtain ⟨ha,hb,_,_⟩ := criteria.mp hy
  exact criteria.mpr ⟨hb,ha,mem_insert_self _ _,by simp [shift,different hy]⟩

lemma reverse : shift (shift D a b y) b a y = D := by
  obtain ⟨_,_,h₁,h₂⟩ := criteria.mp hy
  rw [shift,shift,erase_insert (fun h => h₂ (mem_erase.mp h).2),insert_erase h₁]

lemma degrees (v : V) :
    deg (shift D a b y) v + (if v = a then 1 else 0) =
      deg D v + (if v = b then 1 else 0) := by
  obtain ⟨ha,hb,h₁,h₂⟩ := criteria.mp hy
  have h := DegreeY50.add ha (notMem_erase (key a y) D) v
  rw [insert_erase h₁] at h
  rw [shift,DegreeY50.add hb (fun ht => h₂ (mem_erase.mp ht).2)]
  omega

end SwitchY50
#print axioms SwitchY50.gap
#print axioms SwitchY50.reverse
#print axioms SwitchY50.degrees
