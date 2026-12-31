module
public import LayerU50

@[expose] public section

/-! Each deleted edge is charged exactly once, to an endpoint at which its direction meets a surplus edge. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Local56
namespace LocalU50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C]
  {x y v z : V} {G A : Network V} {L : V → Finset C} {ℓ K : ℝ}
open Shape45 (extra extra_card)
open Trim59 (Directed)

def D (G : Network V) (x : V) :=
  (G.nb x).filter fun y => y ∈ lost G x ∧
    (x ∉ lost G y ∨ Fintype.equivFin V x < Fintype.equivFin V y)

lemma sub (G : Network V) (x : V) : D G x ⊆ G.nb x := filter_subset _ _

lemma cardinal (G : Network V) (x : V) : (D G x).card ≤ (extra G x).card := by
  have h : D G x ⊆ lost G x := fun y hy => (mem_filter.mp hy).2.1
  exact (card_le_card h).trans card_image_le

lemma cover (h : y ∈ G.nb x) :
    ((if y ∈ (N G).nb x then 1 else 0) : ℝ) +
      (if y ∈ D G x then 1 else 0) + (if x ∈ D G y then 1 else 0) = 1 := by
  have e : Fintype.equivFin V x ≠ Fintype.equivFin V y :=
    fun f => G.loopless _ ((Fintype.equivFin V).injective f ▸ h)
  have h' := (G.sym _ _).mp h
  rcases lt_or_gt_of_ne e with hu|hu <;>
    by_cases hy : y ∈ lost G x <;> by_cases hx : x ∈ lost G y <;>
    simp [N,D,hy,hx,h,h',hu,not_lt_of_ge hu.le]

theorem general {h : ℝ} (hc : ∀ x, ((extra G x).card:ℝ) ≤ h) :
    Directed G (N G) (D G) h :=
  ⟨sub G,fun x => (Nat.cast_le.mpr (cardinal G x)).trans (hc x),
    fun _ _ hy => (mem_N.mp hy).1.1,fun _ _ hy => cover hy⟩

omit [Fintype V] in
lemma surplus (H : Frame45.Frame G L ℓ K) (x : V) : (extra G x).card ≤ 2 := by
  have h₁ := extra_card G x
  have h₂ := card_insert_le x (Shape45.ball G x)
  have h₃ := H.ball x
  omega

theorem directed (H : Frame45.Frame G L ℓ K) : Directed G (N G) (D G) 2 :=
  general (fun x => by exact_mod_cast surplus H x)

theorem five (H : GeometryG50.bounded G 5) : Directed G (N G) (D G) 10 := by
  refine general fun x => ?_
  have h₁ := extra_card G x
  have h₂ := H x
  exact_mod_cast (show (extra G x).card ≤ 10 by omega)

end LocalU50
#print axioms LocalU50.directed
#print axioms LocalU50.five
