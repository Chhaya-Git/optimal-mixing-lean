module
public import TripleZ50

@[expose] public section

/-! The switch is recoverable from the reverse ticket. A product
of penalties supported on other edges inside T cannot decrease. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace CompareZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open TicketZ50 ReadyZ50

def undo (D : Links V) (a b : V) (e : Ticket V) :=
  tri a e.1.1 b e.1.2 e.2.1 e.2.2 ∪ (D \ tri a b e.1.1 e.2.1 e.1.2 e.2.2)

def weight (f : V × V → ℝ) (D : Links V) := ∏ e ∈ D, f e

def supported (T : Finset V) (f : V × V → ℝ) :=
  (∀ e, 0 ≤ f e ∧ f e ≤ 1) ∧ (∀ e ∉ keys T, f e = 1)

variable (h : Ready D T a b x y z w)
include h

lemma inverse :
    undo (TripleZ50.change D a b ((x,y),(z,w))) a b ((x,y),(z,w)) = D := by
  have hf := h.fresh
  have ho := h.old
  ext e
  have he := fun hh => disjoint_left.mp hf (show e ∈ _ from hh)
  have hu := fun hh => ho (show e ∈ _ from hh)
  simp only [undo,TripleZ50.change,mem_union,mem_sdiff]
  tauto

lemma ticket (hD : D ⊆ GraphY50.all V) :
    ((x,y),(z,w)) ∈ reverse (graphOf (TripleZ50.change D a b ((x,y),(z,w)))) := by
  refine mem_image.mpr ⟨((x,z),(y,w)),mem_product.mpr ⟨?_,?_⟩,rfl⟩
  · rw [ArcsZ50.mem,edge_valid (TripleZ50.valid h hD)]
    simp [TripleZ50.change,tri]
  rw [ArcsZ50.mem,edge_valid (TripleZ50.valid h hD)]
  simp [TripleZ50.change,tri]

lemma compare {f : V × V → ℝ} (hf : supported T f) (he : f (key a b) = 1) :
    weight f D ≤ weight f (TripleZ50.change D a b ((x,y),(z,w))) := by
  let F := tri a x b y z w
  let U := tri a b x z y w
  have hx := hf.2 (key x z) (fun h' => h.away.1 (EdgesT50.mem.mp h').2.1)
  have hy := hf.2 (key y w) (fun h' => h.away.2 (EdgesT50.mem.mp h').2.1)
  have hu : ∏ e ∈ U, f e = 1 := by
    refine prod_eq_one fun e h' => ?_
    simp only [U,tri,mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl <;> assumption
  have h₁ : ∏ e ∈ F, f e ≤ 1 :=
    (prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun e _ => (hf.1 e).1)
      (fun e _ => (hf.1 e).2)).trans_eq (by simp)
  change (∏ e ∈ D, f e) ≤ ∏ e ∈ U ∪ (D \ F), f e
  rw [prod_union (h.fresh.mono_right sdiff_subset),hu,one_mul,← prod_sdiff h.old]
  exact mul_le_of_le_one_right (prod_nonneg fun e _ => (hf.1 e).1) h₁

end CompareZ50
#print axioms CompareZ50.inverse
#print axioms CompareZ50.compare
