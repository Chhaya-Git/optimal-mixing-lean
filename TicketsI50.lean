module
public import Pairs50Replay

@[expose] public section

/-! Count eligible forward switches, retaining all prescribed edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace TicketsI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ArcsZ50

def forward (F : Links V) (a b : V) (D : Links V) :=
  avoid (graphOf D) (insert a ((graphOf D).nb a)) (insert b ((graphOf D).nb b)) \
    arcs (graphOf F)

def tickets (n d m : ℕ) := n*d - (2*(d+1)*d + 2*m)

def reverse (F : Links V) (a b : V) (D : Links V) :=
  (((graphOf D).nb a) \ ((graphOf F).nb a)) ×ˢ ((graphOf D).nb b)

lemma regular (hD : D ∈ SliceY50.regular V d) : ∀ v, ((graphOf D).nb v).card = d :=
  fun v => congrFun (SliceY50.mem.mp hD).2 v

lemma lower (hD : D ∈ SliceY50.regular V d) (hF : F ⊆ D) (a b : V) :
    tickets (Fintype.card V) d F.card ≤ (forward F a b D).card := by
  have hv := hF.trans (SliceY50.mem.mp hD).1
  have he : (arcs (graphOf F)).card ≤ 2*F.card := by
    rw [DirectionsP50.arrows hv,two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hx := ArcsZ50.lower (regular hD) (insert a ((graphOf D).nb a)) (insert b ((graphOf D).nb b))
  rw [card_insert_of_notMem ((graphOf D).loopless _),card_insert_of_notMem ((graphOf D).loopless _),
    regular hD,regular hD,← two_mul] at hx
  unfold tickets forward
  have hu := card_le_card_sdiff_add_card (s:=avoid (graphOf D) (insert a ((graphOf D).nb a))
    (insert b ((graphOf D).nb b))) (t:=arcs (graphOf F))
  omega

lemma upper (hD : D ∈ SliceY50.regular V d) (hF : F ⊆ D) (a b : V) :
    (reverse F a b D).card = (d - deg F a)*d := by
  have hs : (graphOf F).nb a ⊆ (graphOf D).nb a := by
    intro x hx
    exact (edge_valid (SliceY50.mem.mp hD).1).mpr (hF (edgeOf.mp hx).2)
  rw [reverse,card_product,card_sdiff_of_subset hs,regular hD,regular hD,deg]

lemma budget {m : ℕ} (hn : 8*(d+1) ≤ n) (hm : 4*m ≤ n*d) :
    n*d ≤ 4*tickets n d m := by
  unfold tickets
  have h := Nat.mul_le_mul_right d hn
  rw [mul_assoc] at h
  rw [mul_assoc (2:ℕ)]
  omega

end TicketsI50
#print axioms TicketsI50.lower
#print axioms TicketsI50.upper
#print axioms TicketsI50.budget
