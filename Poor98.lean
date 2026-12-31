module
public import Batch98
public import PartialZ50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

open PartialZ50
variable [DecidableEq C] {P U : Finset C} {h : ℕ}

/-- Count permanent bans only once and ignore blank neighbours. -/
def personal98 (G : Network V) (blank : C) (s : V → C) (S : Finset V) (x : V) :=
  ((G.nb x \ S).image s).erase blank

def poor98 (G : Network V) (s : V → C) (P : Finset C) (h : ℕ) (W : Finset V) :=
  W.filter fun x => (legal G W s P x).card ≤ h+4

theorem first98_of {W : Finset V} (hW : W ⊆ S) (hb : blank ∉ P)
    (ha : ∀ x ∈ S, P ⊆ A x)
    (he : ∀ x ∈ S, (personal98 G blank s S x).card ≤ h) (b : C) :
    first98 G blank b A s S W (poor98 G s P h W) := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  let L := legal G W s P x
  let K := personal98 G blank s S x
  let M := L \ insert b K
  have hL : h+4 < L.card :=
    lt_of_not_ge (fun hlow => hx' (mem_filter.mpr ⟨hx,hlow⟩))
  have hM : 4 ≤ M.card := by
    have hk : K.card ≤ h := he x (hW hx)
    have hk' := card_insert_le b K
    have hn : L.card - (insert b K).card ≤ M.card := le_card_sdiff _ _
    omega
  have hsub : M ⊆ P := fun _ hi => (PartialZ50.mem.mp (mem_sdiff.mp hi).1).1
  refine ⟨M,⟨hM,hsub.trans (ha x (hW hx)),fun H => hb (hsub H),
    fun H => (mem_sdiff.mp H).2 (mem_insert_self _ _)⟩,?_⟩
  intro y hy
  obtain ⟨hy,hmy⟩ := mem_filter.mp hy
  have hne : s y ≠ blank := fun H => hb (H ▸ hsub hmy)
  refine mem_sdiff.mpr ⟨?_,fun hw =>
    (PartialZ50.mem.mp (mem_sdiff.mp hmy).1).2 y hy hw rfl⟩
  by_contra hy'
  exact (mem_sdiff.mp hmy).2 (mem_insert_of_mem (mem_erase.mpr
    ⟨hne,mem_image_of_mem s (mem_sdiff.mpr ⟨hy,hy'⟩)⟩))

variable [Fintype V]

/-- A uniform poor-vertex bound for two ranges of sizes is enough.
The second bound is needed only for the actual survivor set. -/
def few98 (G : Network V) (s : V → C) (P : Finset C) (h : ℕ) (S : Finset V)
    (θ ℓ : ℝ) : Prop :=
  ((poor98 G s P h S).card:ℝ) ≤ θ*Fintype.card V ∧
    ∀ W ⊆ S, (W.card:ℝ) ≤ θ*Fintype.card V →
      ((poor98 G s P h W).card:ℝ) ≤ Fintype.card V/ℓ^10

theorem early98_of {θ : ℝ} (hf : few98 G s P h S θ ℓ) (hb : blank ∉ P)
    (ha : ∀ x ∈ S, P ⊆ A x)
    (he : ∀ x ∈ S, (personal98 G blank s S x).card ≤ h) (b : C) :
    early98 G blank b A s S ℓ := by
  let E := poor98 G s P h S
  have hE : E ⊆ S := filter_subset _ _
  exact ⟨E,poor98 G s P h E,hE,filter_subset _ _,hf.2 E hE hf.1,
    first98_of (Subset.refl S) hb ha he b,first98_of hE hb ha he b⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.first98_of
#print axioms PaperB.Clear97.early98_of
