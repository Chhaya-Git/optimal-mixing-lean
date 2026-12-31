module
public import Choose60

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

lemma represent (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H) (N : Network V)
    (hs : Supported F) (s : Space i t) (x : V) :
    wt N b L H s x * target N b L H F s x = Star53.act b t x * (data F b).b s x := by
  unfold target
  by_cases e : wt N b L H s x = 0
  · have p := product hb hl h N x s
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul] at p
    have k : P b x s = 0 := (mul_eq_zero.mp p.symm).resolve_right hl.ne'
    have a := square hb hs x s
    rw [k,zero_mul] at a
    have z := sq_eq_zero_iff.mp (a.antisymm (sq_nonneg _))
    rw [z,zero_div,mul_zero]
  exact mul_div_cancel₀ _ e

lemma ratio (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H) (N : Network V)
    (F : Space i t → V → ℝ) (x : V) (hx : Star53.act b t x ≤ L) :
    Ratio N b x (boost N b H x) (wt N b L H) (target N b L H F) := by
  intro j
  by_cases e : wt N b L H j x = 0
  · left; simp [target,e]
  right
  refine ⟨e,?_⟩
  linarith only [product hb hl h N x j,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (below hb hl h N x j))]

lemma damped (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H) (N : Network V)
    (x : V) (s : Space i t) :
    (wt N b L H s x)^2 * (boost N b H x s * M N b x s) ≤ L := by
  have e := product hb hl h N x s
  rcases (nnP hb x s).eq_or_lt with z|z
  · have w := below hb hl h N x s
    rw [←z] at w
    rw [le_antisymm w (sq_nonneg _),zero_mul]
    exact hl.le
  apply le_of_mul_le_mul_right _ z
  linarith only [e,mul_nonneg (sq_nonneg (wt N b L H s x)) hl.le]

lemma small (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H) (g : regular G N)
    (x : V) (s : Space i t) :
    wt N b L H s x ^ 2 * (∑ y ∈ N.nb x, wt N b L H s y ^ 2) * boost N b H x s ≤ L := by
  have e := (sum_le_sum (s:=N.nb x) fun y _ => below hb hl h N y s).trans (sum_bound g hb x s)
  have m := mul_le_mul_of_nonneg_left e (mul_nonneg (sq_nonneg (wt N b L H s x))
    (zero_le_one.trans (one hb h N x s)))
  linarith only [damped hb hl h N x s,m]

end Weight60
