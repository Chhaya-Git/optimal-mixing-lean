module
public import Cover68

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
open Next57
variable {D : Finset V} {w : V} {F : Space i t → V → ℝ}
    {R δ W : ℝ}

lemma visits (hb : 0 < b) (hf : Supported F)
    (hr : ∀ y, ((ball G y).card:ℝ) ≤ R)
    (hd : ∀ x ∈ D, Disjoint (ball G x) (ball G w)) (s : Space i t) :
    ∑ x ∈ D, sum_cost (fun j => F j w) b (ball G x) s ≤
      R * work F b (far G (Flat V)) s w := by
  let p := fun y => if y = w then (0:ℝ) else far G (Flat V) w y * grad F b w y s
  have hp (y : V) : 0 ≤ p y := by
    by_cases e : y = w
    · simp [p,e]
    have u : 0 ≤ far G (Flat V) w y := by unfold far Flat;split <;> norm_num
    simp only [p,ite_eq_right e];exact mul_nonneg u (gnn hb _ _ _ _)
  have h : ∑ y, p y = work F b (far G (Flat V)) s w := by
    rw [← add_sum_erase univ p (mem_univ w)]
    have hz : p w = 0 := by simp [p]
    rw [hz,zero_add]
    exact sum_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1
  rw [← h]
  refine le_trans (le_of_eq ?_) (count_balls hr D p hp)
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have v := disjoint_left.mp (hd x hx) hy
  have ne : y ≠ w := fun e => v (mem_insert.mpr (Or.inl e))
  simp only [charge hf v,p,ite_eq_right ne]

lemma integrated (hb : 0 < b) (hf : Supported F)
    (hr : ∀ y, ((ball G y).card:ℝ) ≤ R)
    (hd : ∀ x ∈ D, Disjoint (ball G x) (ball G w)) :
    ∑ x ∈ D, mean (mass b i t) (sum_cost (fun j => F j w) b (ball G x)) ≤
      R * mean (mass b i t) (fun j => work F b (far G (Flat V)) j w) := by
  rw [Local56.many,← scalar]
  exact mono (fun j => (pos hb j).le) (visits hb hf hr hd)
#print axioms integrated

end Smooth68
