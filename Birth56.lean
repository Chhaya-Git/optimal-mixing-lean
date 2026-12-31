module
public import Flip56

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


variable {E : Finset V}

lemma insert_flip (f : Space i t → ℝ) (b : ℝ) (x : V) :
    mean (mass b i t) (fun s => occ x s * f s) =
      act b t x * mean (mass b i t) (fun s => A x s * f (toggle x s)) := by
  let e : Equiv.Perm (Space i t) := ⟨toggle x,toggle x,twice,twice⟩
  unfold mean
  rw [← Equiv.sum_comp e,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change mass b i t (toggle x j) * (occ x (toggle x j) * f (toggle x j)) = _
  rw [← mul_assoc,db]
  ring

lemma insert_avg (f : Space i t → ℝ) (hb : 0 < b) (hx : x ∈ E) (s : Space i t) :
    avg (mass b i t) (ext E) (fun j => occ x j * f j) s =
      act b t x * avg (mass b i t) (ext E) (fun j => A x j * f (toggle x j)) s := by
  apply mul_right_cancel₀ (strict (pos hb) (ext E) s).ne'
  rw [mul_assoc (Star53.act b t x), numerator (pos hb), numerator (pos hb)]
  let g := fun j => (@ite ℝ (ext E j = ext E s) (Classical.propDecidable _) 1 0) * f j
  have u := insert_flip g b x
  unfold g at u
  simp_rw [away hx,mul_left_comm (occ x _),mul_left_comm (A x _)] at u
  refine u.trans (congrArg (Star53.act b t x * ·) ?_)
  refine agree fun j _ => ?_
  by_cases e : ext E j = ext E s <;> simp [e]

lemma birth (hb : 0 < b) (hx : x ∈ E) (s : Space i t) :
    avg (mass b i t) (ext E) (occ x) s =
    act b t x * avg (mass b i t) (ext E) (A x) s := by
  simpa only [mul_one] using insert_avg (fun _ => (1:ℝ)) hb hx s
#print axioms birth
end Local56
