module
public import TicketsI50

@[expose] public section

/-! The ticket specifies two old edges and two fresh edges on four distinct vertices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace ReadyI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open TicketsI50

def pair (a b x y : V) := ({key a b,key x y}:Links V)

structure Ready (D F : Links V) (a b x y : V) : Prop where
  four : [a,b,x,y].Nodup
  old : pair a b x y ⊆ D
  free : Disjoint (pair a b x y) F
  fresh : Disjoint (pair a x b y) D

lemma ready (h : D ⊆ GraphY50.all V) (hF : F ⊆ D) (he : key a b ∈ D)
    (hn : key a b ∉ F) (hi : (x,y) ∈ forward F a b D) : Ready D F a b x y := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
  obtain ⟨h₁,hx,hy⟩ := mem_filter.mp h₁
  simp only [mem_insert,edge_valid h] at hx hy
  rw [ArcsZ50.mem,edge_valid (hF.trans h)] at h₂
  rw [ArcsZ50.mem,edge_valid h] at h₁
  change key x y ∈ D at h₁
  change key x y ∉ F at h₂
  have hab := GraphY50.mem.mp (h he)
  have hxy := GraphY50.mem.mp (h h₁)
  have hba : key b a ∈ D := by rwa [EdgesT50.sym]
  constructor
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  · simp [pair,insert_subset_iff,he,h₁]
  · simp [pair,hn,h₂]
  simp [pair,not_or.mp hx,not_or.mp hy]

end ReadyI50
#print axioms ReadyI50.ready
