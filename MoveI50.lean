module
public import ReadyI50

@[expose] public section

/-! A two-edge switch and its inverse preserve the degree sequence. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace MoveI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ReadyI50

def change (a b : V) (D : Links V) (e : V × V) :=
  pair a e.1 b e.2 ∪ (D \ pair a b e.1 e.2)

def undo (a b : V) (D : Links V) (e : V × V) :=
  pair a b e.1 e.2 ∪ (D \ pair a e.1 b e.2)

lemma append (h : [a,b,x,y].Nodup) (hd : Disjoint (pair a b x y) D) (v : V) :
    deg (pair a b x y ∪ D) v = deg D v + (if v=a then 1 else 0) +
      (if v=b then 1 else 0) + (if v=x then 1 else 0) + (if v=y then 1 else 0) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at h
  simp [pair] at hd
  have ha : key a b ∉ insert (key x y) D := by
    simp only [mem_insert,same_key]; grind
  simp only [pair,insert_union,singleton_union]
  rw [DegreeY50.add (by grind : a ≠ b) ha,
    DegreeY50.add (by grind : x ≠ y) (by grind : key x y ∉ D)]
  omega

variable (h : Ready D F a b x y)
include h

lemma inverse : undo a b (change a b D (x,y)) (x,y) = D := by
  ext e
  have he := fun hh => disjoint_left.mp h.fresh (show e ∈ _ from hh)
  have hu := fun hh => h.old (show e ∈ _ from hh)
  simp only [undo,change,mem_union,mem_sdiff]
  tauto

lemma degrees (v : V) : deg (change a b D (x,y)) v = deg D v := by
  have h₁ : [a,x,b,y].Nodup := by have := h.four; simp at *; grind
  have he := MoveI50.append h.four (disjoint_sdiff (s:=pair a b x y) (t:=D)) v
  rw [union_sdiff_of_subset h.old] at he
  unfold change
  dsimp only
  rw [MoveI50.append h₁ (h.fresh.mono_right sdiff_subset)]
  omega

lemma valid (hD : D ⊆ GraphY50.all V) : change a b D (x,y) ⊆ GraphY50.all V := by
  refine union_subset ?_ (sdiff_subset.trans hD)
  have := h.four
  simp [pair,insert_subset_iff,GraphY50.mem] at *
  grind

lemma regular (hD : D ∈ SliceY50.regular V d) :
    change a b D (x,y) ∈ SliceY50.regular V d := by
  obtain ⟨h₁,h₂⟩ := SliceY50.mem.mp hD
  exact SliceY50.mem.mpr ⟨valid h h₁,(funext (degrees h)).trans h₂⟩

lemma keep (hF : F ⊆ D) : F ⊆ change a b D (x,y) := by
  intro e he
  exact mem_union_right _ (mem_sdiff.mpr ⟨hF he,disjoint_right.mp h.free he⟩)

lemma ticket (hD : D ⊆ GraphY50.all V) (hF : F ⊆ D) :
    (x,y) ∈ TicketsI50.reverse F a b (change a b D (x,y)) := by
  have hw : key a x ∉ F := fun he => disjoint_left.mp h.fresh (by simp [pair]) (hF he)
  simp only [TicketsI50.reverse,mem_product,mem_sdiff,edge_valid (hF.trans hD),edge_valid (valid h hD)]
  simp [hw,change,pair]

end MoveI50
#print axioms MoveI50.inverse
#print axioms MoveI50.regular
#print axioms MoveI50.ticket
