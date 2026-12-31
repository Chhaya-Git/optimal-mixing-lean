module
public import HitI50

@[expose] public section

/-! The sum of internal degrees equals twice the number of canonical internal edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace InsideI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

lemma adjacent (G : Network V) (A : Finset V) (x y : V) :
    y ∈ (graphOf (encode G ∩ keys A)).nb x ↔ x ∈ A ∧ y ∈ G.nb x ∩ A := by
  have he : key x y ∈ encode G ↔ y ∈ G.nb x := by
    rw [← edge_valid (encode_sub G),decode]
  rw [edge_valid (inter_subset_left.trans (encode_sub G)),mem_inter,EdgesT50.mem,he,mem_inter]
  have h : y ∈ G.nb x → x ≠ y := fun h e => G.loopless y (e ▸ h)
  tauto

lemma row (G : Network V) (A : Finset V) (x : V) :
    (graphOf (encode G ∩ keys A)).nb x = if x ∈ A then G.nb x ∩ A else ∅ := by
  ext y
  by_cases h : x ∈ A <;> simp [adjacent,h]

theorem incid (G : Network V) (A : Finset V) :
    G.incid A = 2 * (encode G ∩ keys A).card := by
  rw [← handshake (inter_subset_left.trans (encode_sub G)),Network.incid,
    ← Fintype.sum_ite_mem A (fun x => (G.nb x ∩ A).card)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> simp [deg,row,h]

end InsideI50
#print axioms InsideI50.incid
