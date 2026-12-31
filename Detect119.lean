module
public import Grid119
public import Main118

@[expose] public section

/-! An exact finite grid detects the vanishing of every signed difference. A side length strictly greater than the total number of ports suffices. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V : Type} [Fintype C] [Fintype V] {d m : ℕ} {N : C → Finset C}
  {μ : marked118 C d → ℝ}

theorem orthogonal_vec119 {B : Type} [Fintype B] [DecidableEq B] (hm : 0 < m) (x : B → ℤ)
    (hx : ∀ b, |x b| < (m:ℤ)) :
    (∑ a : B → Fin m, ∏ b, root119 m (a b) ^ x b) =
      if ∀ b, x b = 0 then (m:ℂ)^Fintype.card B else 0 := by
  rw [← Fintype.prod_sum (fun b i => root119 m i ^ x b)]
  simp_rw [orthogonal119 hm _ (hx _)]
  by_cases h : ∀ b, x b = 0
  · simp [h]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨b,hb⟩ := h
  exact prod_eq_zero (mem_univ b) (ite_eq_right hb)

theorem incr_bound119 (hm : Fintype.card V*d < m) (N : C → Finset C)
    (f : V → marked118 C d) (b : reps118 N) :
    |∑ v, increment118 N (f v) b| < (m:ℤ) := by
  rw [total_incr118]
  have h := hist_bound115 (ports115 f) b.val
  have k := hist_bound115 (ports115 f) b.val.swap
  rw [Fintype.card_prod,Fintype.card_fin] at h k
  rw [abs_lt]
  omega

end PaperB.Overlap107
#print axioms PaperB.Overlap107.orthogonal_vec119
#print axioms PaperB.Overlap107.incr_bound119
