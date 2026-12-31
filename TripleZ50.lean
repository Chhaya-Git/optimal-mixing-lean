module
public import ReadyZ50

@[expose] public section

/-! Three disjoint edges give the same degree increment in
any pairing of their six endpoints. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace TripleZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open TicketZ50 ReadyZ50

def change (D : Links V) (a b : V) (e : Ticket V) :=
  tri a b e.1.1 e.2.1 e.1.2 e.2.2 ∪ (D \ tri a e.1.1 b e.1.2 e.2.1 e.2.2)

lemma append (h : [a,b,x,y,z,w].Nodup) (hd : Disjoint (tri a b x y z w) D) (v : V) :
    deg (tri a b x y z w ∪ D) v = deg D v + (if v=a then 1 else 0) +
      (if v=b then 1 else 0) + (if v=x then 1 else 0) + (if v=y then 1 else 0) +
      (if v=z then 1 else 0) + (if v=w then 1 else 0) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at h
  simp [tri] at hd
  have ha : key a b ∉ insert (key x y) (insert (key z w) D) := by
    simp only [mem_insert,same_key]; grind
  have hx : key x y ∉ insert (key z w) D := by
    simp only [mem_insert,same_key]; grind
  simp only [tri,insert_union,singleton_union]
  rw [DegreeY50.add (by grind : a ≠ b) ha,DegreeY50.add (by grind : x ≠ y) hx,
    DegreeY50.add (by grind : z ≠ w) (by grind : key z w ∉ D)]
  omega

variable (h : Ready D T a b x y z w)
include h

lemma degrees (v : V) : deg (change D a b ((x,y),(z,w))) v = deg D v := by
  have h₁ : [a,b,x,z,y,w].Nodup := by have := h.six; simp at *; grind
  have h₂ : [a,x,b,y,z,w].Nodup := by have := h.six; simp at *; grind
  have he := TripleZ50.append h₂
    (disjoint_sdiff (s:=tri a x b y z w) (t:=D)) v
  rw [union_sdiff_of_subset h.old] at he
  unfold change
  dsimp only
  rw [TripleZ50.append h₁ (h.fresh.mono_right sdiff_subset)]
  omega

lemma valid (hD : D ⊆ GraphY50.all V) : change D a b ((x,y),(z,w)) ⊆ GraphY50.all V := by
  have h₁ : [a,b,x,z,y,w].Nodup := by have := h.six; simp at *; grind
  exact union_subset (sub h₁) (sdiff_subset.trans hD)

lemma regular (hD : D ∈ SliceY50.regular V d) :
    change D a b ((x,y),(z,w)) ∈ SliceY50.regular V d := by
  obtain ⟨h₁,h₂⟩ := SliceY50.mem.mp hD
  exact SliceY50.mem.mpr ⟨valid h h₁,(funext (degrees h)).trans h₂⟩

end TripleZ50
#print axioms TripleZ50.degrees
#print axioms TripleZ50.regular
