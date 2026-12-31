module
public import Kernel94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V C : Type*} [Fintype C]

theorem avg_congr (q q' : V → Coupon.Draw C) (f : (V → C) → ℝ) (S : Finset V)
    (hf : ∀ s t, (∀ x ∈ S, s x = t x) → f s = f t)
    (ys : List V) (hq : ∀ y ∈ ys, ∀ i, (q y).p i = (q' y).p i)
    (s t : V → C) (hst : ∀ x ∈ S, s x = t x) :
    average q f ys s = average q' f ys t := by
  induction ys generalizing s t with
  | nil => exact hf s t hst
  | cons y ys ih =>
    rw [average,average]
    apply sum_congr rfl
    intro i _
    rw [hq y (by simp) i]
    apply congrArg (_ * ·)
    refine ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)) _ _ ?_
    intro x hx
    by_cases he : x = y
    · subst x; simp
    · simp [Function.update_of_ne he,hst x hx]

theorem avg_factor (q : V → Coupon.Draw C) (f g : (V → C) → ℝ)
    (ys : List V) (s : V → C)
    (hg : ∀ t : V → C, (∀ z ∉ ys, t z = s z) → g t = g s) :
    average q (fun t => f t*g t) ys s = average q f ys s * g s := by
  have hh (w : V → C) (l : List V) :
      average q (fun t => f t*g s) l w = average q f l w * g s := by
    induction l generalizing w with
    | nil => rfl
    | cons y l ih =>
      rw [average,average,sum_mul]
      exact sum_congr rfl fun _ _ => by rw [ih,mul_assoc]
  rw [← hh]
  apply average_supported q (fun _ => univ) (fun _ _ _ => mem_univ _)
  intro t he _
  rw [hg t he]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.avg_congr
#print axioms PaperB.Redraw93.avg_factor
