module
public import Part57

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

def cost (N : Network V) (F : Space i t → V → ℝ) (b : ℝ) (x y : V) (s : Space i t) :=
  (1 + if available i t s.val y then
    k N (Star53.act b t) (fun j => available i t s.val j) y else 0) *
      err F b x (area G x y) s ^ 2

lemma corner_cost (g : regular G N) (hy : y ∈ N.nb x) (hb : 0 < b)
    (hl : Star53.act b t x ≤ 1) (F : Space i t → V → ℝ) (s : Space i t) :
    let D := area G x y
    let a := Star53.act b t
    let S := sites x D s
    let f := localF F b x D s
    Cube.avg a (fun U => cost N F b x y (fill D s U)) S ≤
      Cube.avg a (fun U => f U ^ 2) S + (1 + ∑ v ∈ S, a v) * f ∅ ^ 2 := by
  intro D a S f
  let d := fun U => cost N F b x y (fill D s U) - f U ^ 2
  have q : Cube.avg a d S ≤ (1 + ∑ v ∈ S, a v) * f ∅ ^ 2 := by
    rw [Cube.avg,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp only [Cube.mass,prod_empty,one_mul,d,cost]
      let j := fill D s ∅
      have v := sum_k g hy hb hl s
      change (1 + if available i t j.val y then k N a (fun v => available i t j.val v) y else 0) *
        f ∅ ^ 2 - f ∅ ^ 2 ≤ _
      split
      · rw [add_mul,one_mul,add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right v (sq_nonneg _)
      rw [add_zero,one_mul,sub_self]
      have p : 0 ≤ ∑ v ∈ S, a v := sum_nonneg fun v _ => (rate_pos hb v t).le
      positivity
    intro U hU hne
    have w : ¬ available i t (fill D s U).val y :=
      fun e => hne (only g hy (mem_powerset.mp hU) e)
    simp only [d,cost,ite_eq_right w,add_zero,one_mul]
    change _ * (f U ^ 2 - f U ^ 2) = _
    ring
  simp only [Cube.avg,d,mul_sub,sum_sub_distrib] at q
  exact (sub_le_iff_le_add'.mp q)

end Next57
