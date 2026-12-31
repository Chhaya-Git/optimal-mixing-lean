module
public import Fibre57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

variable {z₀ : V}

lemma can (h : region G x D) (e : U ⊆ sites x D s) (v : z₀ ∈ sites x D s \ U) :
    available i t (fill D s U).val z₀ := by
  obtain ⟨a,c⟩ := mem_sdiff.mp v
  obtain ⟨u,d,w,f⟩ := mem_filter.mp a
  rw [filled h e]
  refine ⟨d,fun m => (mem_union.mp m).elim w c,?_⟩
  intro j hj m
  rcases mem_union.mp m with z|z
  · exact f j hj z
  exact h.2 z₀ u j hj (mem_filter.mp (e z)).1

lemma increment (h : region G x D) (e : U ⊆ sites x D s) (v : z₀ ∈ sites x D s \ U) :
    toggle z₀ (fill D s U) = fill D s (insert z₀ U) := by
  have m := insert_subset (mem_sdiff.mp v).1 e
  apply Subtype.ext
  rw [push (can h e v),filled h e,filled h m,union_insert]

lemma live (h : region G x D) (e : U ⊆ sites x D s)
    (v : z₀ ∈ D \ ball G x) (a : available i t (fill D s U).val z₀) :
    z₀ ∈ sites x D s \ U := by
  rw [filled h e] at a
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨v,a.1,fun t => a.2.1 (mem_union_left _ t),
    fun j hj t => a.2.2 j hj (mem_union_left _ t)⟩,fun t => a.2.1 (mem_union_right _ t)⟩

lemma avail_equal (h : region G x D) (e : U ⊆ sites x D s) (hx : x ∈ domain t i)
    (f : Space i t → V → ℝ) (b : ℝ) :
    err f b x D (fill D s U) = f (fill D s U) x - slope f b x D s := by
  rw [err,measured f b x D _ _ (exterior h e),A,ite_eq_left (vacant h e hx),mul_one]

end Next57
