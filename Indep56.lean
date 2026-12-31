module
public import Swap56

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

lemma swap (b : ℝ) (g : Safe G (ball G x) D y)
    (f : Space i t → ℝ) (hf : reads (star x) f) (s : Space i t) :
    let m := coeff b D y s
    mean m f * mean m (A x) = mean m (fun j => f j * A x j) * (∑ j, m j) := by
  intro m
  let e : Equiv.Perm (Space i t × Space i t) :=
    ⟨exchange g s,exchange g s,cancel g s,cancel g s⟩
  have h : (∑ p : Space i t × Space i t,
      m p.1 * f p.1 * (m p.2 * A x p.2)) =
      ∑ p : Space i t × Space i t, m p.1 * (f p.1 * A x p.1) * m p.2 := by
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun p _ => ?_
    change m (exchange g s p).1 * f (exchange g s p).1 *
      (m (exchange g s p).2 * A x (exchange g s p).2) = _
    by_cases v : joint D y s p
    · let j : Twin D y s := ⟨p,v⟩
      rw [show exchange g s p = (cross g j).val by rw [exchange,dite_eq_left v]]
      rw [hf _ _ (match_patch j g),swapA j g]
      have w : m (cross g j).val.1 * m (cross g j).val.2 = m p.1 * m p.2 :=
        swap_weight b j g
      change m _ * f p.1 * (m _ * A x p.1) = _
      linarith only [congrArg (· * f p.1 * A x p.1) w]
    rw [show exchange g s p = p by simp [exchange,v]]
    have hn : m p.1 * m p.2 = 0 := off b v
    rcases mul_eq_zero.mp hn with e'|e' <;> simp [e']
  simpa only [Fintype.sum_prod_type,mean,← mul_sum,← sum_mul] using h
#print axioms swap
end Local56
