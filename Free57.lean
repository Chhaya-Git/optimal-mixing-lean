module
public import Project57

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

def region (G : Network V) (x : V) (D : Finset V) :=
  ball G x ⊆ D ∧ ∀ y ∈ D \ ball G x, ∀ v ∈ G.nb y, v ∉ D \ ball G x

def sites (x : V) (D : Finset V) (s : Space i t) :=
  (D \ ball G x).filter (available i t (ext D s))

def fill (D : Finset V) (s : Space i t) (U : Finset V) : Space i t :=
  if h : good i t (ext D s ∪ U) then ⟨_,h⟩ else s

lemma freedom (h : region G x D) (e : U ⊆ sites x D s) :
    good i t (ext D s ∪ U) := by
  have o : ext D s ⊆ s.val := sdiff_subset
  have r : ∀ v ∈ U, v ∈ D \ ball G x ∧ available i t (ext D s) v :=
    fun v hv => mem_filter.mp (e hv)
  constructor
  · refine union_subset (Subset.trans o s.property.1) fun v hv => (r v hv).2.1
  intro v hv z hz ez
  rcases mem_union.mp hv with a|a <;> rcases mem_union.mp ez with c|c
  · exact s.property.2 v (o a) z hz (o c)
  · exact (r z c).2.2.2 v ((G.sym _ _).mp hz) a
  · exact (r v a).2.2.2 z hz c
  · exact h.2 v (r v a).1 z hz (r z c).1

lemma filled (h : region G x D) (e : U ⊆ sites x D s) :
    (fill D s U).val = ext D s ∪ U := by rw [fill,dite_eq_left (freedom h e)]

lemma inside (e : U ⊆ sites x D s) : U ⊆ D :=
  fun _ hv => (mem_sdiff.mp (mem_filter.mp (e hv)).1).1

lemma exterior (h : region G x D) (e : U ⊆ sites x D s) :
    ext D (fill D s U) = ext D s := by
  refine out.mpr fun z hz => ?_
  have v : z ∉ U := fun a => hz (inside e a)
  simp [filled h e,v,Local56.ext,hz]

end Next57
