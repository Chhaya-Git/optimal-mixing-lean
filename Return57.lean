module
public import Free57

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

lemma vacant (h : region G x D) (e : U ⊆ sites x D s) (hx : x ∈ domain t i) :
    available i t (fill D s U).val x := by
  have v (j : V) (hj : j ∈ ball G x) : j ∉ (fill D s U).val := by
    rw [filled h e]
    intro u
    rcases mem_union.mp u with q|q
    · exact (mem_sdiff.mp q).2 (h.1 hj)
    · exact (mem_sdiff.mp (mem_filter.mp (e q)).1).2 hj
  exact ⟨hx,v x (mem_insert_self _ _),fun _ hj => v _ (mem_insert_of_mem hj)⟩

lemma invert (e : ext D r = ext D s) (v : available i t r.val x) :
    r.val ∩ D ⊆ sites x D s := by
  rw [sites,← e]
  intro y hy
  obtain ⟨a,b⟩ := mem_inter.mp hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨b,?_⟩,r.property.1 a,
    fun hy => (mem_sdiff.mp hy).2 b,fun z hz ez => r.property.2 _ a z hz (mem_sdiff.mp ez).1⟩
  intro hy
  rcases mem_insert.mp hy with k|k
  · exact v.2.1 (k ▸ a)
  exact v.2.2 y k a

lemma refill (h : region G x D) (e : U ⊆ sites x D s) :
    (fill D s U).val ∩ D = U := by
  rw [filled h e]
  ext y
  by_cases a : y ∈ D
  · simp [Local56.ext,a]
  have v : y ∉ U := fun w => a (inside e w)
  simp [a,v]

lemma whole (h : region G x D) (e : ext D r = ext D s) (v : available i t r.val x) :
    fill D s (r.val ∩ D) = r := by
  apply Subtype.ext
  rw [filled h (invert e v),← e]
  ext y
  by_cases a : y ∈ D <;> simp [a,Local56.ext]

lemma masses (h : region G x D) (e : U ⊆ sites x D s) (b : ℝ) :
    mass b i t (fill D s U) = weight b t (ext D s) * Cube.mass (Star53.act b t) U := by
  have v : Disjoint (ext D s) U := disjoint_left.mpr fun j hj a => (mem_sdiff.mp hj).2 (inside e a)
  unfold mass weight
  rw [filled h e,prod_union v]
  rfl

end Next57
