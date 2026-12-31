module
public import Jensen92
public import Light92

@[expose] public section

namespace PaperB.Tables92
open Finset Real

/-- Split the flexible mass before choosing the omitted letter.
The same alternative therefore holds for every possible omission. -/
theorem dichotomy {α : Type*} [DecidableEq α] (C : Finset α) (x u : α → ℝ)
    (hu : ∀ i ∈ C, 0 ≤ u i) (hx : ∀ i ∈ C, u i ≤ x i)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 2 ≤ K)
    (hs : (∑ i ∈ C, x i) ≤ C.card*r) {T : ℝ} (hT : 2*T ≤ ∑ i ∈ C, u i) :
    (∀ j : α, exp (-r-1)*((K-1)/(r+K))*T - 1 ≤ ∑ i ∈ C.erase j, exp (-(x i)-1)) ∨
    (∀ j : α, exp (-r-K-1)*(T-(r+K)) ≤ ∑ i ∈ C.erase j, u i*exp (-(x i)-1)) := by
  by_cases h : T ≤ ∑ i ∈ C.filter (fun i => r+K < x i), u i
  · left
    intro j
    have hmass : T ≤ ∑ i ∈ C.filter (fun i => r+K < x i), x i :=
      h.trans (sum_le_sum fun i hi => hx i (mem_filter.mp hi).1)
    have hw : 0 ≤ (K-1)/(r+K) := div_nonneg (by linarith) (by linarith)
    refine le_trans ?_ (heavy_row C x (fun i hi => (hu i hi).trans (hx i hi)) hr hK hs j)
    exact sub_le_sub (mul_le_mul_of_nonneg_left hmass (mul_nonneg (exp_pos _).le hw)) le_rfl
  · right
    rw [← sum_filter_add_sum_filter_not C (fun i => r+K < x i)] at hT
    simp only [not_lt] at hT
    have hmass : T ≤ ∑ i ∈ C.filter (fun i => x i ≤ r+K), u i := by
      linarith only [h, hT]
    intro j
    refine le_trans ?_ (light_row C x u hu hx hr hK j)
    exact mul_le_mul_of_nonneg_left (sub_le_sub hmass le_rfl) (exp_pos _).le

end PaperB.Tables92

#print axioms PaperB.Tables92.dichotomy
