module
public import Graph59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Weight60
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

variable {v : V} {W : V → V → ℝ} {R h : ℝ}

variable {D' : V → Finset V}

open Raise58

omit [Fintype V] in
lemma location (g : regular G N) (hy : y ∈ N.nb x)
    (h : v ∈ area G x y \ ball G x) : v ∈ G.nb y ∧ v ≠ x := by
  obtain ⟨a,k⟩ := mem_sdiff.mp h
  have b := (mem_union.mp a).resolve_left k
  exact ⟨(mem_insert.mp b).resolve_left (fun e =>
    k (e.symm ▸ (show y ∈ ball G x from mem_insert_of_mem (g.1 _ _ hy).1))),
    fun e => k (by rw [e];exact mem_insert_self _ _)⟩

omit [Fintype V] in
lemma far (g : regular G N) (hy : y ∈ N.nb x)
    (h : v ∈ area G x y \ ball G x) {u : V} (hu : u ∈ G.nb v) (ne : u ≠ y) :
    u ∉ area G x y := by
  intro e
  by_cases eu : u ∈ ball G x
  · have p := (g.1 x y hy).2.2 u eu ne v ((G.sym v u).mp hu) (mem_sdiff.mp h).2
    exact p (mem_sdiff.mp h).1
  exact (g.2.1 x y hy).2 v h u hu (mem_sdiff.mpr ⟨e,eu⟩)

omit [Fintype V] in
lemma visible (g : regular G N) (hy : y ∈ N.nb x)
    (h : v ∈ area G x y \ ball G x) : separate G y v :=
  fun _ hu he k => far g hy h hu he (mem_union_right _ (mem_insert_of_mem k))

lemma open_site (g : regular G N) (hy : y ∈ N.nb x)
    (h : v ∈ sites x (area G x y) s) : other y v s = 1 := by
  obtain ⟨a,c⟩ := mem_filter.mp h
  rw [other,ite_eq_left]
  refine ⟨c.1,?_⟩
  intro u hu ne k
  exact c.2.2 u hu (mem_sdiff.mpr ⟨k,far g hy a hu ne⟩)

end Weight60
