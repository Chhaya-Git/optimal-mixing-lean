module
public import Parameters50Replay
public import Graph60Replay

@[expose] public section

/-! Delete a direction only if it contains an endpoint of a surplus edge. Keep an undirected edge precisely when both its directions survive. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Local56
namespace LocalU50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C]
  {x y v z : V} {G A : Network V} {L : V → Finset C} {ℓ K : ℝ}
open Shape45

def lost (G : Network V) (x : V) :=
  (extra G x).image (fun e => dir G x e.1)

def kept (G : Network V) (x y : V) := y ∈ G.nb x ∧ y ∉ lost G x

def N (G : Network V) : Network V where
  nb x := (G.nb x).filter fun y => y ∉ lost G x ∧ x ∉ lost G y
  loopless x h := G.loopless x (mem_filter.mp h).1
  sym x y := by simp only [mem_filter]; have h := G.sym x y; tauto

omit [Fintype V] in
lemma mem_N : y ∈ (N G).nb x ↔ kept G x y ∧ kept G y x := by
  simp only [N,mem_filter,kept]
  have h := G.sym x y
  tauto

omit [Fintype V] in
lemma tree (h : kept G x y) (hd : dir G x v = y)
    (hv : v ∈ Shape45.ball G x) (hz : z ∈ Shape45.ball G x)
    (he : z ∈ G.nb v) : Shape45.tree G x v z := by
  by_contra hn
  exact h.2 (mem_image.mpr ⟨(v,z),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hz⟩,he,hn⟩,hd⟩)

omit [Fintype V] in
lemma grand (h : kept G x y) (hv : v ∈ Y G x y) :
    v ∉ G.nb x ∧ dir G x v = y := by
  have ht := tree h (dir_child G h.1) (mem_ball_child G h.1)
    (mem_ball_grand G h.1 hv) (mem_erase.mp hv).2
  exact (ht.resolve_right (fun k => k.2.1 h.1)).2

omit [Fintype V] in
theorem neighbour (h : kept G x y) (hv : v ∈ Y G x y)
    (hz : z ∈ Shape45.ball G x) (he : z ∈ G.nb v) : z = y := by
  obtain ⟨hn,hd⟩ := grand h hv
  have ht := tree h hd (mem_ball_grand G h.1 hv) hz he
  exact ((ht.resolve_left (fun k => hn k.1)).2.2.symm.trans hd)

end LocalU50
#print axioms LocalU50.neighbour
