module
public import Recursion58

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

theorem pressure (g : regular G N) (hb : 0 < b) (hl : ∀ y, Star53.act b t y ≤ 1)
    (x : V) (s : Space i t) :
    P b x s ≤ Star53.act b t x * damp (B N b x s) := by
  have e : P b x s = Star53.act b t x * avg (mass b i t) (star x) (A x) s :=
    birth hb (mem_insert_self _ _) s
  rw [e]
  refine mul_le_mul_of_nonneg_left ((mono (nn (pos hb) _ _) ?_).trans
    (vacancies g hb hl (Finset.Subset.refl (N.nb x)) s)) (rate_pos hb x t).le
  intro j
  by_cases v : available i t j.val x
  · have k : ∀ y ∈ insert x (N.nb x), y ∉ j.val := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact v.2.1
      exact v.2.2 y (g.1 x y hy).1
    simp only [A,ite_eq_left v,clear,ite_eq_left k,le_refl]
  simp only [A,ite_eq_right v]
  exact (clear_range _ _).1

lemma square (hb : 0 < b) (hs : Supported F) (x : V) (s : Space i t) :
    (Star53.act b t x * (data F b).b s x)^2 ≤
    P b x s * (Star53.act b t x * avg (mass b i t) (star x) (fun j => F j x ^2) s) := by
  let a := Star53.act b t x
  let μ := mass b i t
  let u := slope F b x (ball G x) s
  have e : ∀ j, 2*u*F j x - u^2 * A x j ≤ F j x ^2 := by
    intro j
    unfold A
    split
    · nlinarith only [sq_nonneg (F j x - u)]
    next h => simp [hs j _ h]
  have v := mono (nn (pos hb) (star x) s) e
  rw [Star53.sub,scalar,scalar] at v
  have d : u * avg μ (star x) (A x) s = (data F b).b s x := scale hb hs _ _ _
  change 2*u * (data F b).b s x - u^2 * avg μ (star x) (A x) s ≤
    avg μ (star x) (fun j => F j x ^2) s at v
  have r : P b x s = a * avg μ (star x) (A x) s :=
    birth hb (mem_insert_self _ _) _
  rw [r,←d]
  rw [←d] at v
  have p : 0 ≤ avg μ (star x) (A x) s := (amount hb _ _ _).1
  change (a * _)^2 ≤ _ * (a * _)
  dsimp only [μ]
  dsimp only [μ] at p v
  linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg (sq_nonneg a) p)]

end Raise58
