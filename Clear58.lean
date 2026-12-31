module
public import Raised58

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

def clear (D : Finset V) (s : Space i t) :=
  if ∀ z ∈ D, z ∉ s.val then (1 : ℝ) else 0

lemma clear_range (D : Finset V) (s : Space i t) : 0 ≤ clear D s ∧ clear D s ≤ 1 := by
  unfold clear;split <;> norm_num

lemma split_clear (D : Finset V) (y : V) (s : Space i t) :
    clear (insert y D) s + occ y s * clear D s = clear D s := by
  by_cases e : y ∈ s.val <;> simp [occ,e,clear]

lemma keeps (hy : y ∉ D) (s : Space i t) :
    clear D (toggle y s) = clear D s := by
  have v := away (i:=i) (x:=y) (mem_insert_self y (∅ : Finset V)) s
  refine if_congr (forall_congr' fun z => forall_congr' fun hz =>
    not_congr (out.mp v z ?_)) rfl rfl
  have : z ≠ y := fun e => hy (e ▸ hz)
  simp [this]

lemma both (hx : x ∈ D) (hy : y ∉ D) (s : Space i t) :
    A y s * clear D (toggle y s) = other x y s * clear (insert y D) s := by
  rw [keeps hy]
  by_cases v : ∀ j ∈ D, j ∉ s.val
  · have c : x ∉ s.val := v x hx
    have e : (∀ z ∈ G.nb y, z ≠ x → z ∉ s.val) ↔ ∀ z ∈ G.nb y, z ∉ s.val := by
      refine ⟨fun k z a => ?_,fun k z a _ => k z a⟩
      by_cases w : z = x
      · exact w ▸ c
      exact k z a w
    by_cases d : y ∈ s.val <;> simp [other,A,available,e,clear,d]
  simp [clear,v]

end Raise58
