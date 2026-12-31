module
public import Indep56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}

lemma simplify (h : y ∈ G.nb x) (s : Space i t) : vac y s * A x s = A x s := by
  by_cases a : available i t s.val x
  · simp [vac,occ,a.2.2 y h]
  simp [A,a]

lemma factor (hb : 0 < b) (h : y ∈ G.nb x) (g : Safe G (ball G x) D y)
    (f : Space i t → ℝ) (hf : reads (star x) f) (s : Space i t) :
    let μ := mass b i t
    avg μ (ext D) (fun j => f j * vac y j) s * avg μ (ext D) (A x) s =
    avg μ (ext D) (fun j => f j * A x j) s * (1 - avg μ (ext D) (occ y) s) := by
  intro μ
  have e (k : Space i t → ℝ) : mean (coeff b D y s) k =
      avg μ (ext D) (fun j => k j * vac y j) s := by
    refine sum_congr rfl fun j _ => ?_
    unfold coeff
    dsimp [μ]
    ring
  have m : (∑ j, coeff b D y s j) = 1 - avg μ (ext D) (occ y) s := by
    simp only [coeff,vac,mul_sub,mul_one,sum_sub_distrib,stoch (pos hb)]
    rfl
  have z := swap b g f hf s
  simp only [e,m] at z
  have v : (fun j : Space i t => A x j * vac y j) = A x := by
    funext j;rw [mul_comm,simplify h]
  have w : (fun j : Space i t => f j * A x j * vac y j) = (fun j => f j * A x j) := by
    funext j; rw [mul_assoc,mul_comm (A _ _),simplify h]
  rw [v,w] at z
  exact z

lemma slice {A B : Type*} {p : Ω → A} {q : Ω → B}
    (h : ∀ j, 0 < μ j) (e : finer p q) (s : Ω) (f : Ω → ℝ) :
    avg μ q (fun j => (if p j = p s then 1 else 0)*f j) s * denom μ q s =
       avg μ p f s * denom μ p s := by
  rw [numerator h,numerator h]
  refine agree fun j _ => ?_
  by_cases v : p j = p s
  · simp [v,e j s v]
  simp [v]
end Local56
