module
public import Pressure58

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

variable {e : Space i t → ℝ} {p r' : Space i t → V → ℝ} {W : V → V → ℝ}

def multiplier (N : Network V) (b : ℝ) (x : V) (w : Space i t → ℝ) (s : Space i t) :=
  1 + w s * (M N b x s * damp (B N b x s))

def Allowed (N : Network V) (b H : ℝ) (x : V) (w : Space i t → ℝ) :=
  reads (star x) w ∧ Sees G N x w ∧
  (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≤ H) ∧ (∀ j, w j ≤ 1 + M N b x j)

def Ratio (N : Network V) (b : ℝ) (x : V) (w : Space i t → ℝ)
    (p r' : Space i t → V → ℝ) :=
  ∀ j, r' j x = 0 ∨ (p j x ≠ 0 ∧
    P b x j * Star53.act b t x ≤
      (p j x)^2 * (Star53.act b t x + w j * (M N b x j * P b x j)))

lemma factor (g : regular G N) (hb : 0 < b) (hl : ∀ y, Star53.act b t y ≤ 1)
    (hw : Allowed N b H x w)
    (hr : Ratio N b x w p r') (j : Space i t)
    (hn : r' j x ≠ 0) :
    P b x j ≤ (p j x)^2 * multiplier N b x w j := by
  have e := (Or.resolve_left (hr j) hn).2
  have m := mul_le_mul_of_nonneg_left (pressure g hb hl x j) (M_nn hb N x j)
  have h := mul_le_mul_of_nonneg_left m (hw.2.2.1 j)
  apply le_of_mul_le_mul_right _ (show 0 < Star53.act b t x from rate_pos hb x t)
  unfold multiplier
  linarith only [e,mul_le_mul_of_nonneg_left h (sq_nonneg (p j x))]

lemma local_bound (g : regular G N) (hb : 0 < b) (hl : ∀ y, Star53.act b t y ≤ 1)
    (hs : Supported F) (hw : Allowed N b H x w)
    (hr : Ratio N b x w p r')
    (hp : ∀ j x, p j x * r' j x = Star53.act b t x * (data F b).b j x)
    (j : Space i t) :
    r' j x ^ 2 ≤ Star53.act b t x * (multiplier N b x w j *
      avg (mass b i t) (star x) (fun u => F u x ^2) j) := by
  have a : 0 ≤ Star53.act b t x := (rate_pos hb x t).le
  have c : 0 ≤ avg (mass b i t) (star x) (fun u => F u x ^2) j :=
    sum_nonneg fun v _ => mul_nonneg (nn (pos hb) _ _ _) (sq_nonneg _)
  by_cases h : r' j x = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg a (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (hw.2.2.1 j)
      (mul_nonneg (M_nn hb _ _ _) (Rows55.positive _).le))) c)
  have m := square hb hs x j
  rw [←hp] at m
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ((hr j).resolve_left h).1)
  linarith only [m,mul_le_mul_of_nonneg_right (factor g hb hl hw hr j h) (mul_nonneg a c)]

end Raise58
