module
public import Hit58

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

def B (N : Network V) (b : ℝ) (x : V) (s : Space i t) :=
  ∑ y ∈ N.nb x, Star53.act b t y * other x y s

def prob (b : ℝ) (x y : V) (s : Space i t) :=
  if y ∈ domain t i then
    (Cube.Z (Star53.act b t) (sites x (area G x y) s))⁻¹ else 0

def M (N : Network V) (b : ℝ) (x : V) (s : Space i t) :=
  ∑ y ∈ N.nb x, Star53.act b t y * prob b x y s

lemma B_known (g : regular G N) (b : ℝ) (x : V) :
    reads (star x) (B (i:=i) (t:=t) N b x) := by
  intro j k e
  exact sum_congr rfl fun y h => congrArg (_ * ·) (outside (g.1 x y h).2.1 j k e)

lemma range (x y : V) (s : Space i t) : 0 ≤ other x y s ∧ other x y s ≤ 1 := by
  unfold other;split <;> norm_num

lemma B_nn (hb : 0 < b) (N : Network V) (x : V) (s : Space i t) : 0 ≤ B N b x s :=
  sum_nonneg fun y _ => mul_nonneg (rate_pos hb y t).le (range _ _ _).1

lemma prob_known (b : ℝ) (x y : V) :
    reads (ext (area G x y)) (prob (i:=i) (t:=t) b x y) := by
  intro j k e
  unfold prob sites
  rw [e]

lemma M_known (N : Network V) (b : ℝ) (x : V) :
    reads (star x) (M (i:=i) (t:=t) N b x) := by
  intro j k e
  refine sum_congr rfl fun y _ => congrArg (Star53.act b t y * ·) ?_
  exact prob_known b x y _ _ (Local56.sub (D:=area G x y) subset_union_left i t j k e)

lemma M_nn (hb : 0 < b) (N : Network V) (x : V) (s : Space i t) : 0 ≤ M N b x s := by
  refine sum_nonneg fun v _ => mul_nonneg (rate_pos hb v t).le ?_
  unfold prob
  split
  · exact inv_nonneg.mpr (zero_le_one.trans
      (Cube.normalization _ (fun v => (rate_pos hb v t).le) _))
  exact le_rfl

end Raise58
