module
public import Ratio56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}

def separate (G : Network V) (x y : V) :=
  ∀ z ∈ G.nb y, z ≠ x → z ∉ G.nb x

def other (x y : V) (s : Space i t) :=
    if y ∈ domain t i ∧ ∀ z ∈ G.nb y, z ≠ x → z ∉ s.val then (1:ℝ) else 0

lemma outside (h : separate G x y) :
    reads (star x) (other (i:=i) (t:=t) x y) := by
  intro j k e
  have w : (∀ z ∈ G.nb y, z ≠ x → z ∉ j.val) ↔ ∀ z ∈ G.nb y, z ≠ x → z ∉ k.val := by
    refine forall_congr' fun z => forall_congr' fun a => forall_congr' fun n => ?_
    exact not_congr (out.mp e z (by simp [ball,n,h z a n]))
  simp only [other,w]

lemma other_eq (h : y ∈ G.nb x) (s : Space i t) :
    other x y s * vac y s - occ x s * other x y s = A y s := by
  have g := (G.sym _ _).mp h
  by_cases e : x ∈ s.val
  · have v : y ∉ s.val := s.property.2 _ e y h
    have hv : ¬ available i t s.val y := fun a => a.2.2 x g e
    simp [vac,occ,v,e,A,hv]
  have eq : (∀ z ∈ G.nb y, z ≠ x → z ∉ s.val) ↔ ∀ z ∈ G.nb y, z ∉ s.val := by
    refine ⟨fun k z a => ?_,fun k z a _ => k z a⟩
    by_cases w : z = x
    · exact w ▸ e
    exact k z a w
  by_cases v : y ∈ s.val <;> simp [other,vac,occ,e,v,A,available,eq]

lemma other_both (h : y ∈ G.nb x) (j : Space i t) :
    other x y j * A x j = A x j * A y j := by
  by_cases a : available i t j.val x
  · have e := other_eq h j
    simp [vac,occ,a.2.1,a.2.2 _ h] at e
    rw [e,mul_comm]
  simp [A,a]
end Local56
