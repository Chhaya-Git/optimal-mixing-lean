module
public import Graph60

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Pale61
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

def quadratic (p f : V → ℝ) (x y : V) := p x * f x * (p y * f y)

lemma edge_form (N : Network V) (p f : V → ℝ) :
    Q (adj N p) f = edges N (quadratic p f) := by
  refine sum_congr rfl fun x _ => ?_
  rw [←Fintype.sum_ite_mem (N.nb x) (quadratic p f x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [adj,quadratic,ite_mul,zero_mul]
  split <;> ring

lemma incoming (g : Directed G N D h) (p f : V → ℝ) (hrow : ∀ x, row G p x ≤ L) :
    ∑ x, ∑ y ∈ D x, (p x * (p y * f y))^2 ≤ L * ∑ x, f x ^ 2 := by
  refine le_trans (b:=edges G (fun x y => (p x * (p y * f y))^2)) (sum_le_sum fun x _ =>
    sum_le_sum_of_subset_of_nonneg (g.sub x) fun y _ _ => sq_nonneg _) ?_
  rw [←rev,mul_sum]
  refine sum_le_sum fun x _ => le_trans ?_
    (mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg (f x)))
  simp only [row,mul_pow,mul_sum,sum_mul]
  exact le_of_eq (sum_congr rfl fun y _ => by ring)

lemma outgoing (g : Directed G N D h) (f : V → ℝ) :
    ∑ x, ∑ _y ∈ D x, f x ^ 2 ≤ h * ∑ x, f x ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (g.cap x) (sq_nonneg _)

end Pale61
