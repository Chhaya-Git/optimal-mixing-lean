module
public import Theta116

@[expose] public section

/-! A quantitative bound on the one-step repeat parameter for every
palette in the transition band. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1200000
variable {d Q q : ℕ} {ℓ r : ℝ}

theorem theta_bound116 (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 1/20) :
    (d:ℝ) * |theta116 d Q| ≤ 3*((d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q) := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < (Q:ℝ)-1 := by linarith
  have hp : (0:ℝ) < Q := by linarith
  have hb : 0 < 1-1/(Q:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hu : p (d-1) (Q-1) / p d Q ≤ 3/2 := by
    linarith only [(theta_ratio116 hQ hd ht).2,ht]
  rw [abs_of_neg (theta_neg116 hQ hd),theta_exact116 hQ hd]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ (1-1/(Q:ℝ))^(d-1) / ((Q:ℝ)-1))) (Nat.cast_nonneg (α:=ℝ) d)).trans ?_
  let a := (1-1/(Q:ℝ))^(d-1)
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a / ((Q:ℝ)-1) ≤ 2 * (a / Q) := by
    rw [←mul_div_assoc,div_le_div_iff₀ hx hp]
    linarith only [mul_le_mul_of_nonneg_left hq ha]
  change (d:ℝ)*(a/((Q:ℝ)-1)*(3/2)) ≤ 3*((d:ℝ)*a/Q)
  rw [mul_div_assoc (d:ℝ) a]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d)]

theorem Scale.theta116_small (H : Scale d q ℓ r) :
    (d:ℝ)*|theta116 d (q-1)| ≤ 36*ℓ^2/q ∧ 36*ℓ^2/q ≤ 3/100 := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have h₁ : 12*ℓ^2/q ≤ 1/100 :=
    H.tiny_uniform112.trans (div_le_div_of_nonneg_right
      (pow_le_one₀ H.tol_bounds.1.le H.tol_bounds.2.1) (by norm_num))
  have ht := H.small_uniform112 (by omega : 2 ≤ q-1) (Nat.sub_le q 1)
  rw [show 36*ℓ^2/q = 3*(12*ℓ^2/q) by ring]
  refine ⟨?_,by linarith only [h₁]⟩
  exact (theta_bound116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
    (ht.trans (by linarith only [h₁]))).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.theta_bound116
#print axioms PaperB.Overlap107.Scale.theta116_small
