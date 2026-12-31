module
public import Empty68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}

def cost (f : Space i t → ℝ) (b : ℝ) (y : V) (s : Space i t) :=
  if available i t s.val y then Star53.act b t y * (f s-f (toggle y s))^2 else 0

def sum_cost (f : Space i t → ℝ) (b : ℝ) (D : Finset V) (s : Space i t) :=
  ∑ y ∈ D, cost f b y s

lemma cost_nn (hb : 0 < b) (f : Space i t → ℝ) (y : V) (s : Space i t) :
    0 ≤ cost f b y s := by
  unfold cost; split
  · exact mul_nonneg (rate_pos hb _ _).le (sq_nonneg _)
  exact le_rfl

lemma leaves_cost (b : ℝ) (h : Tree G x) (f : Space i t → ℝ) (s : Space i t) :
    avg (mass b i t) (star x) (sum_cost f b (G.nb x)) s =
      base b (ball G x) s *
        Cube.D (Star53.act b t) (fun U => f (fill (ball G x) s U)) (leaves x s) := by
  have v : ∀ r : Space i t, x ∈ r.val → sum_cost f b (G.nb x) r = 0 :=
    fun r w => sum_eq_zero fun j hj => ite_eq_right (fun a : available i t r.val j =>
      a.2.2 x ((G.sym _ _).mp hj) w)
  refine (cube b h _ v s).trans ?_
  unfold Cube.D Cube.avg
  apply congrArg (base b (ball G x) s * ·)
  refine sum_congr rfl fun U hu => ?_
  apply congrArg (Cube.mass (Star53.act b t) U * ·)
  have e := mem_powerset.mp hu
  symm
  apply Eq.trans (b:=∑ j ∈ leaves x s \ U, cost f b j (fill (ball G x) s U))
  · refine sum_congr rfl fun j hj => ?_
    rw [cost,ite_eq_left (can h e hj),increment h e hj]
  refine sum_subset (fun j hj => (mem_filter.mp (mem_sdiff.mp hj).1).1) ?_
  intro j hj w
  rw [cost,ite_eq_right (fun a => w (live h e hj a))]

def absent (x : V) (f : Space i t → ℝ) (r : Space i t) := if x ∈ r.val then 0 else f r

lemma leaves_mean (b : ℝ) (h : Tree G x) (f : Space i t → ℝ) (s : Space i t) :
    avg (mass b i t) (star x) (absent x f) s =
      base b (ball G x) s *
        Cube.avg (Star53.act b t) (fun U => f (fill (ball G x) s U)) (leaves x s) := by
  refine (cube b h _ (fun r a => by simp [absent,a]) s).trans ?_
  apply congrArg (base b (ball G x) s * ·)
  exact sum_congr rfl fun U hu => by simp [absent,root h (mem_powerset.mp hu)]
#print axioms leaves_cost

end Smooth68
