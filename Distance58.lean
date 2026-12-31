module
public import Swing58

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

lemma distance (h : region G x D) (hx : x ∈ domain t i) (F : Space i t → V → ℝ)
    (b : ℝ) (s : Space i t) :
    Cube.D (Star53.act b t) (fun I => F (fill D s I) x) (sites x D s) =
      Cube.D (Star53.act b t) (localF F b x D s) (sites x D s) := by
  unfold Cube.D Cube.avg
  refine sum_congr rfl fun U hu => congrArg (Cube.mass (Star53.act b t) U * ·)
    (sum_congr rfl fun v hv => ?_)
  have e := mem_powerset.mp hu
  have i := insert_subset (mem_sdiff.mp hv).1 e
  unfold localF
  rw [avail_equal h e hx,avail_equal h i hx]
  ring

end Raise58
