module
public import TicketZ50

@[expose] public section

/-! The six endpoints of an admissible switch are distinct.
The three new edges are absent in the original graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace ReadyZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open TicketZ50

def tri (a b x y z w : V) : Links V := {key a b,key x y,key z w}

structure Ready (D : Links V) (T : Finset V) (a b x y z w : V) : Prop where
  six : [a,b,x,y,z,w].Nodup
  old : tri a x b y z w ⊆ D
  fresh : Disjoint (tri a b x z y w) D
  away : z ∉ T ∧ w ∉ T

lemma ready (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hD : D ⊆ GraphY50.all V)
    (hm : key a b ∉ D) (h : ((x,y),(z,w)) ∈ forward (graphOf D) T a b) :
    Ready D T a b x y z w := by
  let G := graphOf D
  obtain ⟨hx,hy,hxy,hw,hz,hv⟩ := TicketZ50.mem.mp h
  have hab' : b ∉ G.nb a := fun he => hm ((edge_valid hD).mp he)
  have hba' : a ∉ G.nb b := fun he => hab' ((G.sym _ _).mpr he)
  have h₁ : x ≠ a := fun he => G.loopless a (he ▸ hx)
  have h₂ : y ≠ b := fun he => G.loopless b (he ▸ hy)
  have h₃ : x ≠ b := fun he => hab' (he ▸ hx)
  have h₄ : y ≠ a := fun he => hba' (he ▸ hy)
  have h₅ : w ≠ z := fun he => G.loopless z (he ▸ hw)
  simp only [block,mem_union,mem_insert,not_or] at hz hv
  refine ⟨?_,?_,?_,hz.1,hv.1⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  · simp only [tri,insert_subset_iff,singleton_subset_iff]
    exact ⟨(edge_valid hD).mp hx,(edge_valid hD).mp hy,(edge_valid hD).mp hw⟩
  have hx' : key x z ∉ D := fun he => hz.2.2.2 ((edge_valid hD).mpr he)
  have hy' : key y w ∉ D := fun he => hv.2.2.2 ((edge_valid hD).mpr he)
  simp [tri,hm,hx',hy']

lemma sub (h : [a,b,x,y,z,w].Nodup) : tri a b x y z w ⊆ GraphY50.all V := by
  simp only [tri,insert_subset_iff,singleton_subset_iff,GraphY50.mem]
  simp at h
  tauto

end ReadyZ50
#print axioms ReadyZ50.ready
