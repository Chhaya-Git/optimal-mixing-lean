module
public import Redraw93

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V C : Type*} [Fintype C]

/-- Average a statistic of the final assignment. Each vertex in the
list is redrawn independently, with its distribution fixed at the start. -/
def average (q : V → Coupon.Draw C) (f : (V → C) → ℝ) :
    List V → (V → C) → ℝ
  | [], s => f s
  | y :: ys, s => ∑ i, (q y).p i * average q f ys (Function.update s y i)

theorem average_mono (q : V → Coupon.Draw C) {f g : (V → C) → ℝ}
    (h : ∀ s, f s ≤ g s) (ys : List V) (s : V → C) :
    average q f ys s ≤ average q g ys s := by
  induction ys generalizing s with
  | nil => exact h s
  | cons y ys ih =>
    simp only [average]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) ((q y).pos i)

theorem average_const (q : V → Coupon.Draw C) (ys : List V) (s : V → C) (a : ℝ) :
    average q (fun _ => a) ys s = a := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [average,ih,←sum_mul,(q y).total,one_mul]

theorem average_sub (q : V → Coupon.Draw C) (ys : List V) (s : V → C)
    (f g : (V → C) → ℝ) :
    average q (fun t => f t-g t) ys s = average q f ys s - average q g ys s := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [average,ih,mul_sub,sum_sub_distrib]

/-- Averages are supported on assignments that agree off the redraw set
and use colours in the specified lists. -/
theorem average_supported (q : V → Coupon.Draw C) (L : V → Finset C)
    (h : ∀ y i, (q y).p i ≠ 0 → i ∈ L y)
    (ys : List V) (s : V → C) (f g : (V → C) → ℝ)
    (he : ∀ t : V → C, (∀ y ∉ ys, t y = s y) → (∀ y ∈ ys, t y ∈ L y) → f t = g t) :
    average q f ys s = average q g ys s := by
  induction ys generalizing s with
  | nil =>
    exact he s (fun _ _ => rfl) (by simp)
  | cons y ys ih =>
    rw [average,average]
    apply sum_congr rfl
    intro i _
    by_cases hq : (q y).p i = 0
    · simp [hq]
    apply congrArg ((q y).p i * ·)
    apply ih
    intro t hoff hon
    apply he t
    · intro z hz
      rw [List.mem_cons,not_or] at hz
      exact (hoff z hz.2).trans (Function.update_of_ne hz.1 _ _)
    · intro z hz
      by_cases ht : z ∈ ys
      · exact hon z ht
      have hy : z = y := (List.mem_cons.mp hz).resolve_right ht
      subst z
      rw [hoff y ht,Function.update_self]
      exact h y i hq

end PaperB.Redraw93
#print axioms PaperB.Redraw93.average_supported
#print axioms PaperB.Redraw93.average_sub
