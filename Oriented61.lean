module
public import Form61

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

theorem oriented (g : Directed G N D h) (p f : V → ℝ) (hrow : ∀ x, row G p x ≤ L)
    (hh : 0 < h) (hz : 0 < z) (hb : h*L ≤ z^2) :
    Q (adj N p) f - Q (adj G p) f ≤ 2*z * ∑ x, f x ^2 := by
  rw [edge_form,edge_form,Trim59.remove g (quadratic p f) (fun x y => mul_comm _ _)]
  apply le_of_mul_le_mul_left _ (mul_pos hh hz)
  have k (x y : V) : h*z*(2* -quadratic p f x y) ≤
      z^2 * f x ^ 2 + h^2 * (p x * (p y * f y))^2 := by
    unfold quadratic
    linarith only [sq_nonneg (z*f x + h*(p x*(p y*f y)))]
  have m := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=D x) fun y _ => k x y
  simp only [sum_add_distrib,←mul_sum] at m
  have hn : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [m,mul_le_mul_of_nonneg_left (incoming g p f hrow) (sq_nonneg h),
    mul_le_mul_of_nonneg_left (outgoing g f) (sq_nonneg z),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hh.le hn)]

def restrict (X : Finset V) (p : V → ℝ) := fun x => if x ∈ X then 0 else p x

theorem cut_form (G : Network V) (X : Finset V) (p f : V → ℝ) :
    Q (adj (cut G X) p) f = Q (adj G (restrict X p)) f := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [adj,restrict,mem_cut,hx,hy]

end Pale61
