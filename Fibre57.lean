module
public import Return57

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

def base (b : ℝ) (D : Finset V) (s : Space i t) :=
  weight b t (ext D s) / denom (mass b i t) (ext D) s

lemma positive (hb : 0 < b) (D : Finset V) (s : Space i t) :
    0 < base b D s :=
  div_pos (prod_pos fun j _ => rate_pos hb j t) (strict (pos hb) _ _)

lemma cube (b : ℝ) (h : region G x D) (hx : x ∈ domain t i)
    (f : Space i t → ℝ) (hf : ∀ r, ¬ available i t r.val x → f r = 0) (s : Space i t) :
    avg (mass b i t) (ext D) f s =
      base b D s * Cube.avg (Star53.act b t) (fun U => f (fill D s U)) (sites x D s) := by
  let R := univ.filter (fun j : Space i t => ext D j = ext D s ∧ available i t j.val x)
  let g := fun j => K (mass b i t) (ext D) s j * f j
  have e : avg (mass b i t) (ext D) f s = ∑ j ∈ R, g j := by
    refine (sum_subset (subset_univ R) ?_).symm
    intro j _ n
    by_cases u : ext D j = ext D s
    · have a : ¬available i t j.val x := fun z => n (mem_filter.mpr ⟨mem_univ _,u,z⟩)
      simp [hf j a]
    simp [K,u]

  rw [e,Cube.avg,mul_sum]
  symm
  refine sum_bij (fun U _ => fill D s U) ?_ ?_ ?_ ?_
  · intro U hU
    have u := mem_powerset.mp hU
    exact mem_filter.mpr ⟨mem_univ _,exterior h u,vacant h u hx⟩
  · intro U hU W hW e
    exact (refill h (mem_powerset.mp hU)).symm.trans
      ((congrArg (fun j : Space i t => j.val ∩ D) e).trans (refill h (mem_powerset.mp hW)))
  · intro r hr
    obtain ⟨v,w⟩ := (mem_filter.mp hr).2
    exact ⟨r.val ∩ D,mem_powerset.mpr (invert v w),whole h v w⟩
  · intro U hU
    have u := mem_powerset.mp hU
    dsimp only [g]
    rw [K,ite_eq_left (exterior h u),masses h u]
    unfold base
    ring

end Next57
