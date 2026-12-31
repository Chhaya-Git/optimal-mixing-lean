module
public import Damping133

@[expose] public section

/-! Raising the perturbed characteristic function to the number of
independent vertices preserves Gaussian decay near each maximum. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1400000

theorem power133 {n : ℕ} {x y R : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (h : x^2 ≤ (1+y^2)/2 + 2*(R/√(n:ℝ))^2) :
    x^n ≤ exp (R^2 - (n:ℝ)*(1-y^2)/4) := by
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hu : x ≤ exp (R^2/n - (1-y^2)/4) := by
    apply (sq_le_sq₀ hx (exp_pos _).le).mp
    rw [sq (exp _),←exp_add]
    exact le_trans (by linarith only [h]) (Real.add_one_le_exp _)
  have ht := pow_le_pow_left₀ hx hu n
  rw [←exp_nat_mul,mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
    ←mul_div_assoc] at ht
  exact ht

theorem gap133 {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a/2 ≤ 1 - exp (-(2*a)) := by
  rw [le_sub_comm,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*a))
    (show 0 ≤ 1-a/2 by linarith))
  linarith only [ha,mul_le_mul_of_nonneg_left ha' ha]

theorem near_power133 {n : ℕ} {x y R c u : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (h : x^2 ≤ (1+y^2)/2 + 2*(R/√(n:ℝ))^2)
    (hy : 0 ≤ y) (hu : y ≤ exp (-c*u^2)) (hc : 0 < c) (hs : c*u^2 ≤ 1) :
    x^n ≤ exp (R^2 - (n:ℝ)*c*u^2/8) := by
  have hy' := pow_le_pow_left₀ hy hu 2
  rw [sq (exp _),←exp_add,show -c*u^2 + -c*u^2 = -(2*(c*u^2)) by ring] at hy'
  have hg := (gap133 (by positivity) hs).trans (sub_le_sub_left hy' (1:ℝ))
  refine (power133 hn hx h).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.power133
#print axioms PaperB.Overlap107.gap133
#print axioms PaperB.Overlap107.near_power133
