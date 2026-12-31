module
public import Holes67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t} {E T : Finset V}

theorem step (hb : 0 < b) (hy : y ∈ E) (hT : y ∉ T) (hf : Fixed E T y s) :
    prob b E (insert y T) s = (1 - chance b y s) * prob b E T s := by
  let μ := mass b i t
  let a := Star53.act b t y
  let c := if possible y s then (1:ℝ) else 0
  have e : prob b E T s = prob b E (insert y T) s +
      avg μ (Local56.ext E) (fun j => occ y j * clear T j) s := by
    unfold prob avg mean
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [split_clear y j, mul_add]
  rw [insert_avg _ hb hy] at e
  have u : avg μ (Local56.ext E) (fun j => A y j * clear T (toggle y j)) s =
      c * prob b E (insert y T) s := by
    unfold prob avg mean
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : Local56.K μ (Local56.ext E) s j = 0
    · change _ = c * (Local56.K μ (Local56.ext E) s j * _); simp [h]
    simp only [stable hT,split_A hf (matchK h)]
    exact (mul_left_comm _ c _)
  rw [u] at e
  have ht : 0 < 1 + Star53.act b t y := add_pos one_pos (rate_pos hb y t)
  rw [e]
  by_cases h : possible y s
  · simp only [chance,c,ite_eq_left h,one_mul]
    field_simp
    ring
  simp [chance,c,h]

theorem complement (hb : 0 < b) (E : Finset V) (s : Space i t) (x : V) :
    prob b E {x} s = 1 - avg (mass b i t) (Local56.ext E) (occ x) s := by
  apply eq_sub_iff_add_eq.mpr
  unfold prob avg mean
  rw [← sum_add_distrib,← stoch (pos hb) (Local56.ext E) s]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : x ∈ j.val <;> simp [clear,occ,h]

lemma blank (hb : 0 < b) (E : Finset V) (s : Space i t) :
    prob b E ∅ s = 1 := by
  simpa [prob,avg,mean,clear] using stoch (pos hb) (Local56.ext E) s
#print axioms step

end Vacant67
