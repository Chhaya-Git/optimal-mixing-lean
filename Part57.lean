module
public import Form57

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

def area (G : Network V) (x y : V) := ball G x ∪ ball G y

def regular (G N : Network V) :=
  Clean G N ∧ (∀ x y, y ∈ N.nb x → region G x (area G x y)) ∧
    ∀ x y, y ∈ N.nb x → ∀ v ∈ N.nb x, y ≠ v →
    Disjoint (area G x y \ ball G x) (area G x v \ ball G x)

omit [Fintype V] in
lemma down (g : regular G N) (hy : y ∈ N.nb x) {v : V} (hv : v ∈ G.nb y) (e : v ≠ x) :
    v ∈ area G x y \ ball G x :=
  mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_of_mem hv),fun h =>
    (mem_insert.mp h).elim e ((g.1 x y hy).2.1 v hv e)⟩

lemma only (g : regular G N) (hy : y ∈ N.nb x) (e : U ⊆ sites x (area G x y) s)
    (v : available i t (fill (area G x y) s U).val y) : U = ∅ := by
  have h := g.2.1 _ _ hy
  rw [filled h e] at v
  apply eq_empty_of_forall_notMem
  intro j hj
  have r := mem_sdiff.mp (mem_filter.mp (e hj)).1
  have k := (mem_union.mp r.1).resolve_left r.2
  have a : j ∈ G.nb y := (mem_insert.mp k).resolve_left fun z =>
    r.2 (z.symm ▸ (show y ∈ ball G x from mem_insert_of_mem (g.1 x y hy).1))
  exact v.2.2 j a (mem_union_right _ hj)

lemma sum_k (g : regular G N) (hy : y ∈ N.nb x) (hb : 0 < b)
    (hl : Star53.act b t x ≤ 1) (s : Space i t) :
    let D := area G x y
    let j := fill D s ∅
    let a := Star53.act b t
    k N a (fun v => available i t j.val v) y ≤ 1 + ∑ v ∈ sites x D s, a v := by
  intro D j a
  let S := sites x D s
  have hx : x ∉ S :=
    fun e => (mem_sdiff.mp (mem_filter.mp e).1).2 (mem_insert_self _ _)
  let U := (N.nb y).filter (fun v => available i t j.val v)
  have u : U ⊆ insert x S := by
    intro v hv
    obtain ⟨e,w⟩ := mem_filter.mp hv
    by_cases t : v = x
    · exact mem_insert.mpr (Or.inl t)
    have h := down g hy (g.1 _ _ e).1 t
    exact mem_insert_of_mem (mem_sdiff.mp (live (g.2.1 x y hy) (empty_subset _) h w)).1
  unfold k load
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg u (fun v _ _ => (rate_pos hb v t).le)).trans ?_
  rw [sum_insert hx]
  exact add_le_add hl le_rfl

end Next57
