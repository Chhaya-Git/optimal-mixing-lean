module
public import Site56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

def ext (E : Finset V) (s : Space i t) := s.val \ E

def ball (G : Network V) (x : V) := insert x (G.nb x)
def star (x : V) (s : Space i t) := ext (ball G x) s
def edge (x y : V) (s : Space i t) := ext (ball G x ∪ ball G y) s

lemma out {E : Finset V} : ext E s = ext E r ↔
    ∀ j ∉ E, (j ∈ s.val ↔ j ∈ r.val) := by
  constructor
  · intro h j hj
    exact (show j ∈ s.val ↔ j ∈ ext E s by simp [ext,hj]).trans
      (by rw [h];simp [ext,hj])
  intro h
  ext j
  simp only [ext,mem_sdiff]
  by_cases a : j ∈ E
  · simp [a]
  rw [h j a]

lemma finer_left (i : C) (t : LState G S) (x y : V) :
    finer (star x : Space i t → _) (edge x y) := by
  intro j k e
  exact out.mpr fun v hv => out.mp e v (fun h => hv (mem_union_left _ h))

lemma away {E : Finset V} (hx : x ∈ E) (s : Space i t) :
    ext E (toggle x s) = ext E s := by
  refine out.mpr fun v hv => ?_
  have ne : v ≠ x := by rintro rfl; exact hv hx
  by_cases h : x ∈ s.val
  · simp [pop h,ne]
  by_cases a : available i t s.val x
  · simp [push a,ne]
  simp [toggle,h,a]

lemma db (b : ℝ) (x : V) (s : Space i t) :
    mass b i t (toggle x s) * occ x (toggle x s) =
    mass b i t s * (act b t x * A x s) := by
  by_cases h : x ∈ s.val
  · simp [occ,pop h,A,available,h]
  by_cases a : available i t s.val x
  · simp only [mass,weight,occ,push a,prod_insert h,mem_insert_self,ite_true,A,a,Star53.act]
    ring
  simp [toggle,h,a,occ,A]
end Local56
