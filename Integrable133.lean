module
public import Torus133
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! Domination by a product of one-dimensional Gaussian densities works
with the supremum norm, including on the empty product. -/
noncomputable section
namespace PaperB.Overlap107
open MeasureTheory Real Finset

theorem integrable133 (B : Type) [Fintype B] {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Integrable (fun x : B → ℝ => exp (A - c*‖x‖^2)) := by
  let s := c / ((Fintype.card B : ℝ) + 1)
  have hs : 0 < s := by unfold s; positivity
  have hb : Integrable (fun x : B → ℝ => ∏ b, exp (-s * (x b)^2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ : B => fun y : ℝ => exp (-s*y^2))
      (fun _ => integrable_exp_neg_mul_sq hs)
  refine (hb.const_mul (exp A)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← Real.exp_sum, ← Real.exp_add,
    Real.exp_le_exp, ← mul_sum, neg_mul, ← sub_eq_add_neg]
  apply sub_le_sub_left
  have h : ∑ b, (x b)^2 ≤ ((Fintype.card B : ℝ) + 1) * ‖x‖^2 := by
    calc
      _ ≤ ∑ _ : B, ‖x‖^2 := by
        apply sum_le_sum
        intro b _
        simpa only [Real.norm_eq_abs,sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x b) 2
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left h hs.le).trans
  rw [← mul_assoc, show s * ((Fintype.card B : ℝ)+1) = c from
    div_mul_cancel₀ _ (by positivity)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.integrable133
