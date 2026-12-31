module
public import Inner133

@[expose] public section

/-! The Gaussian normalising factor and its dependence on sample size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
variable {C : Type} [Fintype C]

theorem factor_square133 (N : C → Finset C) (d : ℕ) (M : ℝ)
    (hd : 0 < d) (hM : 0 < M) :
    (factor133 N d 1 M)^2 = (2*Real.pi*((d:ℝ)/M))^Fintype.card (reps118 N) / 2 := by
  have hp : 0 < 2 * Real.pi * ((d:ℝ)/M) := by positivity
  rw [factor133, Nat.cast_one, mul_one, sq, ← Real.exp_add,
    show ∀ a b : ℝ, (a/2-b/2)+(a/2-b/2) = a-b by intros; ring,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_log hp, Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem factor_eq133 (N : C → Finset C) (d n : ℕ) (M : ℝ)
    (hd : 0 < d) (hn : 0 < n) (hM : 0 < M) :
    factor133 N d n M = factor133 N d 1 M * (√(n:ℝ))^Fintype.card (reps118 N) := by
  have hp : 0 < 2 * Real.pi * ((d:ℝ)/M) := by positivity
  have hx : 0 < (n:ℝ) := by positivity
  unfold factor133
  rw [Nat.cast_one, mul_one, ← mul_assoc (2 * Real.pi) ((d:ℝ)/M),
    Real.log_mul hp.ne' hx.ne', ← Real.exp_log (pow_pos (Real.sqrt_pos.mpr hx)
      (Fintype.card (reps118 N))), Real.log_pow, Real.log_sqrt hx.le, ← Real.exp_add]
  congr 1
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.factor_eq133
#print axioms PaperB.Overlap107.factor_square133
