module
public import Left56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}
variable {F : Space i t → V → ℝ}

variable {N : Network V}

def Clean (G N : Network V) :=
  ∀ x y, y ∈ N.nb x → y ∈ G.nb x ∧
    separate G x y ∧ Safe G (ball G x) (ball G x ∪ ball G y) y

theorem consistent (hb : 0 < b) (hs : Supported F) (g : Clean G N)
    (hl : ∀ v, Star53.act b t v ≤ L) (hl' : L ≤ 1/4) :
    (data F b).Consistent N (mass b i t) L := by
  intro x y hN
  obtain ⟨h,sep,gx⟩ := g x y hN
  let D := ball G x ∪ ball G y
  have hx : ball G x ⊆ D := subset_union_left
  have hy : ball G y ⊆ D := subset_union_right
  have h' := (G.sym _ _).mp h
  have gy : Safe G (ball G y) D x := by
    unfold D; rw [union_comm]; exact (g y x ((N.sym _ _).mp hN)).2.2
  refine ⟨K _ (ext D),fun f => preserve (pos hb) _ f,?_⟩
  intro s
  refine ⟨nn (pos hb) _ s,stoch (pos hb) _ s,_,_,
    side F hb hs h hx hl hl' s,side F hb hs h' hy hl hl' s,?_,?_⟩
  · exact joint_left hb hs h sep gx hl hl' s
  intro j hj
  have e := matchK hj
  refine ⟨recover hb hs h hx gx hl hl' e,recover hb hs h' hy gy hl hl' e,
    transfer_P hb h gx hx (hl y) hl' e,transfer_P hb h' gy hy (hl x) hl' e,
    rfl,rfl,rfl,?_⟩
  change avg _ (star y) (err F b y (ball G y ∪ ball G x)) j =
    avg _ (star y) (err F b y D) j
  rw [union_comm (ball G y)]

end Local56
