module
public import ArcsZ50

@[expose] public section

/-! Choices for a three-edge switch that inserts a prescribed
edge ab inside T and inserts no other edge inside T. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace TicketZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ArcsZ50

abbrev Ticket (V : Type*) := (V × V) × (V × V)

def pairs (G : Network V) (a b : V) := (G.nb a ×ˢ G.nb b).filter fun e => e.1 ≠ e.2

def block (G : Network V) (T : Finset V) (x y : V) :=
  T ∪ insert x (insert y (G.nb x))

def choices (G : Network V) (T : Finset V) (x y : V) :=
  avoid G (block G T x y) (block G T y x)

def forward (G : Network V) (T : Finset V) (a b : V) :=
  (pairs G a b ×ˢ arcs G).filter fun e => e.2 ∈ choices G T e.1.1 e.1.2

def reverse (G : Network V) :=
  (arcs G ×ˢ arcs G).image (fun e => ((e.1.1,e.2.1),(e.1.2,e.2.2)))

def tickets (n d u : ℕ) := d*(d-1)*((n-2*(u+d+2))*d)

lemma rev (h : ∀ x, (G.nb x).card = d) :
    (reverse G).card ≤ (Fintype.card V*d)^2 := by
  refine card_image_le.trans_eq ?_
  rw [card_product,total h,sq]

lemma mem : ((x,y),(z,w)) ∈ forward G T a b ↔
    x ∈ G.nb a ∧ y ∈ G.nb b ∧ x ≠ y ∧ w ∈ G.nb z ∧
      z ∉ block G T x y ∧ w ∉ block G T y x := by
  simp only [forward,pairs,choices,avoid,mem_filter,mem_product,ArcsZ50.mem]
  tauto

variable (h : ∀ x, (G.nb x).card = d)
include h

omit [Fintype V] in
lemma bound (T : Finset V) (x y : V) : (block G T x y).card ≤ T.card+d+2 := by
  have ht := (card_union_le T (insert x (insert y (G.nb x)))).trans
    (Nat.add_le_add_left ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_insert_le y (G.nb x)) _)) _)
  unfold block
  have := h x
  omega

lemma aux (T : Finset V) (x y : V) :
    (Fintype.card V-2*(T.card+d+2))*d ≤ (choices G T x y).card := by
  have ht := lower h (block G T x y) (block G T y x)
  have he := Nat.mul_le_mul_right d (Nat.add_le_add (bound h T x y) (bound h T y x))
  unfold choices
  rw [Nat.sub_mul,two_mul]
  omega

omit [Fintype V] in
lemma first (a b : V) : d*(d-1) ≤ (pairs G a b).card := by
  rw [show (pairs G a b).card = ∑ _ ∈ pairs G a b, (1:ℕ) by simp,pairs,sum_filter,sum_product]
  calc
    _ = ∑ _ ∈ G.nb a, (d-1) := by simp [h]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have he : (G.nb b).filter (fun y => (x,y).1 ≠ (x,y).2) = (G.nb b).erase x := by
        ext y; simp [and_comm,ne_comm]
      rw [he,← h b]
      exact pred_card_le_card_erase

theorem fwd (T : Finset V) (a b : V) :
    tickets (Fintype.card V) d T.card ≤ (forward G T a b).card := by
  rw [show (forward G T a b).card = ∑ _ ∈ forward G T a b, (1:ℕ) by simp,
    forward,sum_filter,sum_product]
  refine le_trans (Nat.mul_le_mul_right _ (first h a b)) ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have ht : (arcs G).filter (fun f => f ∈ choices G T e.1 e.2) = choices G T e.1 e.2 :=
    by ext; simp [choices,avoid]
  exact (aux h T e.1 e.2).trans_eq (congrArg card ht.symm)

end TicketZ50
#print axioms TicketZ50.rev
#print axioms TicketZ50.fwd
