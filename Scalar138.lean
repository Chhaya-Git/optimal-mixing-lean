module
public import Root136

@[expose] public section

/-! The square roots of the variances of the individual Poisson
likelihood ratios are summable. A single triangle term ensures a
strictly positive contribution after loops and double edges disappear. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

variable {d q : ℕ} {ℓ r : ℝ}

private theorem sqrt_exp138 {x A : ℝ} {i : ℕ} (hA : 0 ≤ A)
    (h : x ≤ A * (1/4:ℝ)^i) :
    √(exp x - 1) ≤ √(A * exp A) * (1/2:ℝ)^i := by
  have hxA := h.trans (mul_le_of_le_one_right hA
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)))
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [←exp_add,neg_add_cancel,exp_zero] at he
  have hb : exp x - 1 ≤ x * exp x := by linarith only [he]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(hb.trans (mul_le_mul h (exp_le_exp.mpr hxA) (exp_pos _).le
    (by positivity))).trans_eq ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul,mul_comm i 2,pow_mul,
    show (1/2:ℝ)^2 = 1/4 by norm_num]
  ring

namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem summable138 :
    Summable (fun i : ℕ => Real.sqrt (Real.exp (means125 d i * (biases125 d q i)^2) - 1)) := by
  obtain ⟨b,C,_,hb,h⟩ := H.geometric116
  have hd : 1 ≤ d := H.params117.2.2.1
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (√(C^2 * exp (C^2)))
  refine Summable.of_nonneg_of_le (fun _ => sqrt_nonneg _) ?_ hs
  intro i
  have ht := cycle_term116 hd h (i+1)
  rw [hb,pow_succ] at ht
  apply sqrt_exp138 (sq_nonneg C)
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) i) (by norm_num)) (sq_nonneg C))

theorem bias_pos138 (i : ℕ) (hi : 2 ≤ i) : 0 < 1 + biases125 d q i :=
  H.walk_pos116 (i+1) (by omega)

theorem triangle138 : 0 < biases125 d q 2 := H.delta_three116.1

theorem nonzero138 : ∃ i : ℕ, 2 ≤ i ∧ biases125 d q i ≠ 0 :=
  ⟨2,le_rfl,H.triangle138.ne'⟩

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.summable138
#print axioms PaperB.Overlap107.Scale.bias_pos138
#print axioms PaperB.Overlap107.Scale.triangle138
#print axioms PaperB.Overlap107.Scale.nonzero138
