module
public import Balance65

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}
theorem reverse_dir (g : Directed G N D h) (p f : V → ℝ) (hrow : ∀ x, row G p x ≤ L)
    (hh : 0 < h) (hz : 0 < z) (hb : h*L ≤ z^2) :
    Q (adj G p) f - Q (adj N p) f ≤ 2*z * ∑ x, f x ^2 := by
  rw [edge_form,edge_form,sym_remove g]
  have hsame (x y : V) : quadratic p f x y + quadratic p f y x = 2 * quadratic p f x y := by
    unfold quadratic; ring
  simp only [hsame,←mul_sum]
  apply le_of_mul_le_mul_left _ (mul_pos hh hz)
  have k (x y : V) : h*z*(2*quadratic p f x y) ≤
      z^2 * f x ^ 2 + h^2 * (p x * (p y * f y))^2 := by
    unfold quadratic
    linarith only [sq_nonneg (z*f x - h*(p x*(p y*f y)))]
  have m := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=D x) fun y _ => k x y
  simp only [sum_add_distrib,←mul_sum] at m
  have hn : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [m,mul_le_mul_of_nonneg_left (incoming g p f hrow) (sq_nonneg h),
    mul_le_mul_of_nonneg_left (outgoing g f) (sq_nonneg z),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hh.le hn)]


end Stable65
