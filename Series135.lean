module
public import Main134
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Termwise integration of an absolutely summable sequence on the
closed unit interval. The derivative is taken only on its interior. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

def primitive135 (c : ℕ → ℝ) (t : ℝ) := ∑' n : ℕ, c n * t^(n+1) / ((n:ℝ)+1)

private theorem monomial_bound135 (x : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖x*t^n‖ ≤ |x| := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

private theorem primitive_bound135 (c : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖c n * t^(n+1) / ((n:ℝ)+1)‖ ≤ |c n| := by
  rw [norm_div,Real.norm_eq_abs ((n:ℝ)+1),abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  exact (div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans
    (monomial_bound135 _ _ ht)

theorem primitive_deriv135 (c : ℕ → ℝ) (h : Summable (fun n => |c n|))
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (primitive135 c) (∑' n : ℕ, c n * t^n) t := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (x : ℝ) => c n * x^(n+1) / ((n:ℝ)+1))
    (g' := fun n (x : ℝ) => c n * x^n)
    h isOpen_Ioo isPreconnected_Ioo ?_ ?_ ht ?_ ht
  · intro n y _
    have hy := ((hasDerivAt_pow (n+1) y).const_mul (c n)).div_const ((n:ℝ)+1)
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hy
    convert hy using 1
    field_simp
  · exact fun n _ hy => monomial_bound135 _ n (Set.Ioo_subset_Icc_self hy)
  exact Summable.of_norm_bounded h (fun n => primitive_bound135 c n (Set.Ioo_subset_Icc_self ht))

theorem primitive_cont135 (c : ℕ → ℝ) (h : Summable (fun n => |c n|)) :
    ContinuousOn (primitive135 c) (Set.Icc (0:ℝ) 1) :=
  continuousOn_tsum (f := fun n (x : ℝ) => c n * x^(n+1) / ((n:ℝ)+1))
    (fun _ => by fun_prop) h (fun n _ ht => primitive_bound135 c n ht)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.primitive_deriv135
#print axioms PaperB.Overlap107.primitive_cont135
