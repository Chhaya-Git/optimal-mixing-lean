module
public import Separate60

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

def wt (N : Network V) (b L H : ℝ) (s : Space i t) (x : V) :=
  √(P b x s * L / (L + boost N b H x s * (M N b x s * P b x s)))

def target (N : Network V) (b L H : ℝ) (F : Space i t → V → ℝ)
    (s : Space i t) (x : V) :=
  (Star53.act b t x * (data F b).b s x) / wt N b L H s x

lemma nnP (hb : 0 < b) (x : V) (s : Space i t) : 0 ≤ P b x s :=
  (bounded hb (le_refl _) (mem_insert_self _ _) s).1

lemma one (hb : 0 < b) (h : 1 ≤ H) (N : Network V) (x : V) (s : Space i t) :
    1 ≤ boost N b H x s :=
  le_min (le_add_of_nonneg_right (M_nn hb N x s)) h

lemma product (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H)
    (N : Network V) (x : V) (s : Space i t) :
    wt N b L H s x ^ 2 * (L + boost N b H x s * (M N b x s * P b x s)) =
      P b x s * L := by
  have d := (nnP hb x s)
  have c := lt_of_lt_of_le zero_lt_one (one hb h N x s)
  have m := M_nn hb N x s
  unfold wt
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

lemma below (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H)
    (N : Network V) (x : V) (s : Space i t) :
    wt N b L H s x ^2 ≤ P b x s := by
  have e := product hb hl h N x s
  have a := (zero_le_one.trans (one hb h N x s))
  have c := mul_nonneg (sq_nonneg (wt N b L H s x))
    (mul_nonneg a (mul_nonneg (M_nn hb N x s) (nnP hb x s)))
  exact le_of_mul_le_mul_right (by linarith only [e,c]) hl

end Weight60
