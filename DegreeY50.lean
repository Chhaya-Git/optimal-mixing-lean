module
public import LawY50

@[expose] public section

/-! Adding an edge changes exactly two rows. Each edge
contributes two to the total degree. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace DegreeY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 EdgesT50

def deg (D : Links V) (v : V) := ((graphOf D).nb v).card

variable {D : Links V}

lemma same_key : key v y = key a b ↔ (v = a ∧ y = b) ∨ (v = b ∧ y = a) := by
  constructor
  · intro h
    rcases form v y with h₁|h₁ <;> rcases form a b with h₂|h₂ <;>
      rw [h₁,h₂] at h <;> simp only [Prod.mk.injEq] at h <;> grind
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact EdgesT50.sym _ _

lemma rows (D : Links V) (he : a ≠ b) (v : V) :
    (graphOf (insert (key a b) D)).nb v =
      if v = a then insert b ((graphOf D).nb v)
      else if v = b then insert a ((graphOf D).nb v)
      else (graphOf D).nb v := by
  ext y
  split_ifs <;> simp only [edgeOf,mem_insert,same_key] <;> grind

lemma add (he : a ≠ b) (hn : key a b ∉ D) (v : V) :
    deg (insert (key a b) D) v =
      deg D v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  have h₁ : b ∉ (graphOf D).nb a := fun h => hn (edgeOf.mp h).2
  have h₂ : a ∉ (graphOf D).nb b := fun h => h₁ (((graphOf D).sym _ _).mpr h)
  by_cases hv : v = a
  · subst v; simp [deg,rows D he,he,h₁]
  by_cases hu : v = b
  · subst v; simp [deg,rows D he,hv,h₂]
  simp [deg,rows D he,hv,hu]

theorem handshake (h : D ⊆ GraphY50.all V) : ∑ v, deg D v = 2*D.card := by
  induction D using Finset.induction_on with
  | empty =>
    have he (v : V) : (graphOf (∅ : Links V)).nb v = ∅ := by ext; simp [edgeOf]
    simp [deg,he]
  | @insert e D hn ih =>
    obtain ⟨he,hD⟩ := insert_subset_iff.mp h
    obtain ⟨he,hne⟩ := ends he
    rw [card_insert_of_notMem hn,he]
    rw [he] at hn
    simp_rw [add hne hn,sum_add_distrib,ih hD]
    simp
    omega

theorem complete :
    2 * (GraphY50.all V).card = Fintype.card V * (Fintype.card V-1) := by
  have he (v : V) : (graphOf (GraphY50.all V)).nb v = univ.erase v := by
    ext y; simp [edgeOf,GraphY50.mem,ne_comm]
  rw [← handshake (Subset.refl _)]
  simp [deg,he]

end DegreeY50
#print axioms DegreeY50.handshake
#print axioms DegreeY50.complete
