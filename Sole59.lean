module
public import Graph58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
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

/-- Only one occupied neighbour of y survives this test. -/
def sole (y v : V) (s : Space i t) :=
  if G.nb y ∩ s.val = {v} then (1:ℝ) else 0

lemma sole_nn (y v : V) (s : Space i t) : 0 ≤ sole y v s := by
  unfold sole; split <;> norm_num

lemma one_hit (y : V) (s : Space i t) (f : ℝ) :
    ∑ v ∈ D, occ v s * (sole y v s * f^2) ≤ f^2 := by
  by_cases e : ∃ v ∈ D, G.nb y ∩ s.val = {v}
  · obtain ⟨v,hv,h⟩ := e
    rw [sum_eq_single_of_mem v hv]
    · have a : v ∈ s.val := (mem_inter.mp (h.symm ▸ mem_singleton_self v :
          v ∈ G.nb y ∩ s.val)).2
      simp [occ,a,sole,h]
    intro w _ he
    have n : v ≠ w := Ne.symm he
    simp [sole,h,n]
  push Not at e
  rw [sum_eq_zero (fun v hv => by simp [sole,e v hv])]
  exact sq_nonneg _

lemma lone (hv : v ∈ G.nb y) (a : available i t s.val v)
    (c : available i t s.val y) : sole y v (toggle v s) = 1 := by
  have e : G.nb y ∩ (toggle v s).val = {v} := by
    ext j
    rw [push a,mem_inter,mem_insert,mem_singleton]
    refine ⟨fun h => h.2.resolve_right (c.2.2 _ h.1),?_⟩
    rintro rfl
    exact ⟨hv,Or.inl rfl⟩
  simp [sole,e]

end Trim59
