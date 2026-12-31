module
public import Insert57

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

def grad (F : Space i t → V → ℝ) (b : ℝ) (x v : V) (s : Space i t) :=
  if available i t s.val x ∧ available i t s.val v then
    Star53.act b t v * (F s x - F (toggle v s) x)^2 else 0

lemma gnn (hb : 0 < b) (F : Space i t → V → ℝ) (x v : V) (s : Space i t) :
    0 ≤ grad F b x v s := by
  unfold grad
  split
  · exact mul_nonneg (rate_pos hb _ _).le (sq_nonneg _)
  exact le_rfl

def price (F : Space i t → V → ℝ) (b : ℝ) (x : V) (D : Finset V) (s : Space i t) :=
  ∑ v ∈ D \ ball G x, grad F b x v s

def localF (F : Space i t → V → ℝ) (b : ℝ) (x : V) (D : Finset V)
    (s : Space i t) (U : Finset V) := err F b x D (fill D s U)

lemma form (h : region G x D) (hx : x ∈ domain t i) (F : Space i t → V → ℝ)
    (b : ℝ) (s : Space i t) :
    avg (mass b i t) (ext D) (price F b x D) s =
      base b D s * Cube.D (Star53.act b t) (localF F b x D s) (sites x D s) := by
  have v : ∀ r : Space i t, ¬ available i t r.val x → price F b x D r = 0 :=
    fun r w => sum_eq_zero fun j _ => by simp [grad,w]
  rw [cube b h hx _ v]
  unfold Cube.D Cube.avg
  apply congrArg (base b D s * ·)
  refine sum_congr rfl fun U hu => ?_
  apply congrArg (Cube.mass (Star53.act b t) U * ·)
  have e := mem_powerset.mp hu
  symm
  apply Eq.trans (b:=∑ j ∈ sites x D s \ U, grad F b x j (fill D s U))
  · refine sum_congr rfl fun j hj => ?_
    have d := insert_subset (mem_sdiff.mp hj).1 e
    rw [grad,ite_eq_left (And.intro (vacant h e hx) (can h e hj)),increment h e hj]
    unfold localF
    rw [avail_equal h e hx,avail_equal h d hx]
    ring
  · refine sum_subset (fun j hj => (mem_filter.mp (mem_sdiff.mp hj).1).1) ?_
    intro j hj w
    rw [grad,ite_eq_right (fun f => w (live h e hj f.2))]

end Next57
