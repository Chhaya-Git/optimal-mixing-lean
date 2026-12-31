module
public import Leaves68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}
lemma refill (h : Tree G x) (e : U ⊆ leaves x s) :
    (fill (ball G x) s U).val ∩ (ball G x) = U := by
  rw [filled h e]
  ext y
  by_cases a : y ∈ (ball G x)
  · simp [Local56.ext,a]
  have v : y ∉ U := fun w => a (inside x e w)
  simp [a,v]

lemma whole (h : Tree G x) (e : Local56.ext (ball G x) r = Local56.ext (ball G x) s) (v : x ∉ r.val) :
    fill (ball G x) s (r.val ∩ (ball G x)) = r := by
  apply Subtype.ext
  rw [filled h (invert e v),← e]
  ext y
  by_cases a : y ∈ (ball G x) <;> simp [a,Local56.ext]

lemma masses (h : Tree G x) (e : U ⊆ leaves x s) (b : ℝ) :
    mass b i t (fill (ball G x) s U) = weight b t (Local56.ext (ball G x) s) * Cube.mass (Star53.act b t) U := by
  have v : Disjoint (Local56.ext (ball G x) s) U := disjoint_left.mpr fun j hj a => (mem_sdiff.mp hj).2 (inside x e a)
  unfold mass weight
  rw [filled h e,prod_union v]
  rfl

variable {z₀ : V}

lemma can (h : Tree G x) (e : U ⊆ leaves x s) (v : z₀ ∈ leaves x s \ U) :
    available i t (fill (ball G x) s U).val z₀ := by
  obtain ⟨a,c⟩ := mem_sdiff.mp v
  obtain ⟨u,d,w,f⟩ := mem_filter.mp a
  rw [filled h e]
  refine ⟨d,fun m => (mem_union.mp m).elim w c,?_⟩
  intro j hj m
  rcases mem_union.mp m with z|z
  · exact f j hj z
  exact h z₀ u j hj (mem_filter.mp (e z)).1

lemma increment (h : Tree G x) (e : U ⊆ leaves x s) (v : z₀ ∈ leaves x s \ U) :
    toggle z₀ (fill (ball G x) s U) = fill (ball G x) s (insert z₀ U) := by
  have m := insert_subset (mem_sdiff.mp v).1 e
  apply Subtype.ext
  rw [push (can h e v),filled h e,filled h m,union_insert]

lemma live (h : Tree G x) (e : U ⊆ leaves x s)
    (v : z₀ ∈ G.nb x) (a : available i t (fill (ball G x) s U).val z₀) :
    z₀ ∈ leaves x s \ U := by
  rw [filled h e] at a
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨v,a.1,fun t => a.2.1 (mem_union_left _ t),
    fun j hj t => a.2.2 j hj (mem_union_left _ t)⟩,fun t => a.2.1 (mem_union_right _ t)⟩

lemma cube (b : ℝ) (h : Tree G x)
    (f : Space i t → ℝ) (hf : ∀ r, x ∈ r.val → f r = 0) (s : Space i t) :
    avg (mass b i t) (Local56.ext (ball G x)) f s =
      base b (ball G x) s * Cube.avg (Star53.act b t) (fun U => f (fill (ball G x) s U)) (leaves x s) := by
  let R := univ.filter (fun j : Space i t => Local56.ext (ball G x) j = Local56.ext (ball G x) s ∧ x ∉ j.val)
  let g := fun j => K (mass b i t) (Local56.ext (ball G x)) s j * f j
  have e : avg (mass b i t) (Local56.ext (ball G x)) f s = ∑ j ∈ R, g j := by
    refine (sum_subset (subset_univ R) ?_).symm
    intro j _ n
    by_cases u : Local56.ext (ball G x) j = Local56.ext (ball G x) s
    · have a : ¬x ∉ j.val := fun z => n (mem_filter.mpr ⟨mem_univ _,u,z⟩)
      simp [hf j (not_not.mp a)]
    simp [K,u]

  rw [e,Cube.avg,mul_sum]
  symm
  refine sum_bij (fun U _ => fill (ball G x) s U) ?_ ?_ ?_ ?_
  · intro U hU
    have u := mem_powerset.mp hU
    exact mem_filter.mpr ⟨mem_univ _,exterior h u,root h u⟩
  · intro U hU W hW e
    exact (refill h (mem_powerset.mp hU)).symm.trans
      ((congrArg (fun j : Space i t => j.val ∩ (ball G x)) e).trans (refill h (mem_powerset.mp hW)))
  · intro r hr
    obtain ⟨v,w⟩ := (mem_filter.mp hr).2
    exact ⟨r.val ∩ (ball G x),mem_powerset.mpr (invert v w),whole h v w⟩
  · intro U hU
    have u := mem_powerset.mp hU
    dsimp only [g]
    rw [K,ite_eq_left (exterior h u),masses h u]
    unfold base
    ring

#print axioms cube

end Smooth68
