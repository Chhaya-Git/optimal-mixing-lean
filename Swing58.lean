module
public import Point58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

lemma full (g : regular G N) (hy : y ∈ N.nb x) (s : Space i t) (u : y ∈ domain t i) :
    other x y (fill (area G x y) s ∅) = 1 := by
  rw [other,ite_eq_left]
  refine ⟨u,fun j hj _ => ?_⟩
  rw [filled (g.2.1 _ _ hy) (empty_subset _),union_empty]
  exact fun r => (mem_sdiff.mp r).2 (mem_union_right _ (mem_insert_of_mem hj))

lemma fixed (g : regular G N) (hy : y ∈ N.nb x) {v : V} (hv : v ∈ N.nb x) (hne : v ≠ y)
    (e : U ⊆ sites x (area G x y) s) :
    other x v (fill (area G x y) s U) = other x v (fill (area G x y) s ∅) := by
  have w (j : V) (hj : j ∈ G.nb v) (h : j ≠ x) : j ∉ U := fun k =>
    disjoint_left.mp (g.2.2 x v hv y hy hne) (down g hv hj h)
      (mem_filter.mp (e k)).1
  unfold other
  rw [filled (g.2.1 _ _ hy) e,filled (g.2.1 _ _ hy) (empty_subset _),union_empty]
  refine if_congr (and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj =>
    forall_congr' fun h => ?_) rfl rfl
  simp only [mem_union,w j hj h,or_false]

lemma swing (g : regular G N) (hy : y ∈ N.nb x)
    (e : U ⊆ sites x (area G x y) s) (hb : 0 < b) (hl : Star53.act b t y ≤ 1) :
    B N b x (fill (area G x y) s ∅) ≤ B N b x (fill (area G x y) s U) + 1 := by
  let f := fun j v => Star53.act b t v * other x v (fill (area G x y) s j)
  have r : (∑ v ∈ N.nb x, (f ∅ v - f U v)) ≤ 1 := by
    rw [sum_eq_single_of_mem y hy]
    · exact (sub_le_self _ (mul_nonneg (rate_pos hb _ _).le (range _ _ _).1)).trans
        ((mul_le_of_le_one_right (rate_pos hb _ _).le (range _ _ _).2).trans hl)
    intro v hv h
    dsimp [f]
    rw [fixed g hy hv h e,sub_self]
  rw [sum_sub_distrib] at r
  exact sub_le_iff_le_add'.mp r

end Raise58
