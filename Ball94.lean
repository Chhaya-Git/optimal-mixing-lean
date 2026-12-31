module
public import Retain94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset
variable {V : Type*}

def closed (G : Network V) (S : Finset V) := S ∪ S.biUnion G.nb

def near (G : Network V) (k : ℕ) (x : V) := (closed G)^[k] {x}

theorem near_zero (G : Network V) (x : V) : near G 0 x = {x} := rfl

theorem near_succ (G : Network V) (k : ℕ) (x : V) :
    near G (k+1) x = closed G (near G k x) :=
  Function.iterate_succ_apply' (closed G) k {x}

theorem near_self (G : Network V) (k : ℕ) (x : V) : x ∈ near G k x := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih =>
    rw [near_succ]
    exact mem_union_left _ ih

/-- A ball about a neighbour lies inside the ball of radius one larger. -/
theorem near_step {G : Network V} {x y : V} (h : y ∈ G.nb x) (k : ℕ) :
    near G k y ⊆ near G (k+1) x := by
  have hmono : Monotone (closed G) := fun _ _ hsub =>
    union_subset_union hsub (biUnion_subset_biUnion_of_subset_left G.nb hsub)
  have hsub : ({y} : Finset V) ⊆ closed G {x} :=
    singleton_subset_iff.mpr (mem_union_right _
      (mem_biUnion.mpr ⟨x, mem_singleton_self _, h⟩))
  unfold near
  rw [Function.iterate_succ_apply]
  exact hmono.iterate k hsub

theorem near_symm (G : Network V) (k : ℕ) (x y : V) :
    y ∈ near G k x ↔ x ∈ near G k y := by
  have hflip (u v : V) : v ∈ near G k u → u ∈ near G k v := by
    induction k generalizing u v with
    | zero => simp [near_zero, eq_comm]
    | succ k ih =>
      intro hv
      rw [near_succ] at hv
      rcases mem_union.mp hv with hv | hv
      · rw [near_succ]
        exact mem_union_left _ (ih u v hv)
      · obtain ⟨z,hz,he⟩ := mem_biUnion.mp hv
        exact near_step ((G.sym z v).mp he) k (ih u z hz)
  exact ⟨hflip x y, hflip y x⟩

theorem near_size {G : Network V} {d : ℕ} (hr : ∀ x, (G.nb x).card = d)
    (k : ℕ) (x : V) : (near G k x).card ≤ (d+1)^k := by
  induction k with
  | zero => simp [near_zero]
  | succ k ih =>
    rw [near_succ, closed, pow_succ]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_left (card_biUnion_le (s := near G k x) (t := G.nb)) _).trans
    simp only [hr, sum_const, smul_eq_mul]
    rw [add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ ih

theorem far_disjoint {G : Network V} {k : ℕ} {x y : V}
    (hf : y ∉ near G (k+1) x) : Disjoint (G.nb x) (near G k y) :=
  disjoint_left.mpr fun z hz hy => hf (near_step hz k ((near_symm G k y z).mp hy))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.near_zero
#print axioms PaperB.Redraw93.near_succ
#print axioms PaperB.Redraw93.near_self
#print axioms PaperB.Redraw93.near_step
#print axioms PaperB.Redraw93.near_symm
#print axioms PaperB.Redraw93.near_size
#print axioms PaperB.Redraw93.far_disjoint
