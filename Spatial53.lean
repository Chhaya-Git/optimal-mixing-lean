module
public import Assemble53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


variable {a : V → ℝ} {L z : ℝ}

def adj (G : Network V) (w : V → ℝ) :=
  fun x y => if y ∈ G.nb x then w x * w y else 0

lemma spatial (G : Network V) (u w p t : V → ℝ) (hw : ∀ x, w x * t x = u x) :
    Q (scale (adj G w) p) t = edges G (fun x y => u x * u y / (1-p x-p y)) := by
  unfold Q edges
  refine sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_ite_mem (G.nb x) (fun y => u x*u y/(1-p x-p y))]
  refine sum_congr rfl fun y _ => ?_
  simp only [scale,adj,ite_div,zero_div,ite_mul,zero_mul]
  refine if_congr Iff.rfl ?_ rfl
  rw [← hw x,← hw y]
  ring

/-- Spectral estimate for the signed interaction on a single sample. -/
theorem atSample {Ω : Type*} (m : Fields Ω V) (a w t : V → ℝ) (i : Ω)
    (hw : ∀ x, w x * t x = a x * m.b i x)
    (hp : ∀ x, 0 ≤ m.p i x ∧ m.p i x ≤ L)
    (hl : L < 1/2) {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ f, -d * (∑ x, f x ^ 2) ≤ Q (adj G w) f) :
    -(d / (1-2*L)) * (∑ x, t x ^ 2) ≤ edges G (m.star a i) := by
  have e := shift hd ha hp hl t
  rw [spatial G _ w _ t hw] at e
  refine e.trans (cmp fun x y _ => ?_)
  unfold Fields.star kernel
  exact le_of_eq (by ring)

end Star53
