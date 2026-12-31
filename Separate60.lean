module
public import Bound60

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

/-- No edge from a branch to a different retained branch. -/
def separated (G N : Network V) :=
  ∀ x y, y ∈ N.nb x → ∀ u ∈ N.nb x, y ≠ u →
  ∀ v ∈ area G x y \ ball G x, ∀ z ∈ G.nb v, z ∉ area G x u \ ball G x

lemma fixed (_g : regular G N) (l : separated G N) (hy : y ∈ N.nb x)
    {u : V} (hu : u ∈ N.nb x) (ne : y ≠ u) (e : ext (area G x u) s = ext (area G x u) r) :
    sites x (area G x y) s = sites x (area G x y) r := by
  refine filter_congr fun v hv => ?_
  have a : v ∉ ext (area G x y) s := fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hv).1
  have c : v ∉ ext (area G x y) r := fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hv).1
  have h : ∀ z ∈ G.nb v,
      z ∈ ext (area G x y) s ↔ z ∈ ext (area G x y) r := by
    intro z hz
    by_cases k : z ∈ area G x y
    · simp [Local56.ext,k]
    have n : z ∉ area G x u := fun p =>
      l x y hy u hu ne v hv z hz (mem_sdiff.mpr ⟨p,fun a => k (mem_union_left _ a)⟩)
    simp only [Local56.ext,mem_sdiff,out.mp e z n]
  have d := forall_congr' fun z => forall_congr' fun hz => not_congr (h z hz)
  simp only [available,a,c,d]

lemma observed (g : regular G N) (l : separated G N) (b : ℝ) (x : V) :
    Sees G N x (M (i:=i) (t:=t) N b x) := by
  intro u hu j r e
  refine sum_congr rfl fun y hy => congrArg (Star53.act b t y * ·) ?_
  by_cases k : y = u
  · subst y
    exact prob_known b x u j r e
  unfold prob
  rw [fixed g l hy hu k e]

def boost (N : Network V) (b H : ℝ) (x : V) (s : Space i t) := min (1+M N b x s) H

lemma legal (g : regular G N) (l : separated G N) (hb : 0 < b) (hH : 1 ≤ H) (x : V) :
    Allowed N b H x (boost (i:=i) (t:=t) N b H x) := by
  refine ⟨?_,?_,fun j => le_min (by linarith [M_nn hb N x j]) (by linarith),
     fun _ => min_le_right _ _,fun _ => min_le_left _ _⟩
  · intro j r e
    simp only [boost,M_known N b x j r e]
  intro u hu j r e
  simp only [boost,observed g l b x u hu j r e]

end Weight60
