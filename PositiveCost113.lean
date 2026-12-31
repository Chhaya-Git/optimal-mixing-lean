module
public import PositiveScale113

@[expose] public section

/-! Charge the excess over the product of the two marginal exponential
weights to the linear allowance and a single square. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q D : ℕ} {ℓ r a c m δ : ℝ}

theorem Scale.positive_cost113 (H : Scale D q ℓ r) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hi : |((q:ℝ)-1)*a-1| ≤ tol q) (hj : |((q:ℝ)-1)*c-1| ≤ tol q)
    (hm : 0 ≤ m) (hs : ((q:ℝ)-1)*m ≤ 1/40)
    (hδ : 0 ≤ δ) (hm' : m ≤ a*c+δ) :
    (D:ℝ)*δ*((1+4*fine112 q ℓ)*exp ((D:ℝ)*(1-a-c+m-1))) ≤
    (D:ℝ)*δ*(exp (-(D:ℝ)*a)*exp (-(D:ℝ)*c)) + tol q/(8*q)*δ + √q*δ^2 := by
  have hq := H.qp
  have hD : 0 < (D:ℝ) := by linarith only [H.dp,H.qp]
  have ht := H.tol_bounds.1
  let A := exp (-(D:ℝ)*a) * exp (-(D:ℝ)*c)
  let y := (D:ℝ)*m
  let F := 4*fine112 q ℓ + (D:ℝ)*(a*c)
  have hA : 0 < A := by unfold A; positivity
  have hF : 0 ≤ F := by unfold F fine112; positivity
  have hsq : (D:ℝ)^2*A*exp y ≤ √q := H.positive_square113 ha hc hi hj hm hs
  have hlin : (D:ℝ)*A*exp y*F ≤ tol q/(8*q) := by
    have h₁ : (D:ℝ)^2*A*exp y*F ≤ tol q :=
      (mul_le_mul hsq (H.positive_charge113 ha hc hi hj) hF (by positivity)).trans_eq
       (by field_simp)
    apply le_of_mul_le_mul_left _ hD
    refine le_trans (b := tol q) (by linarith only [h₁]) ?_
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right H.dp ht.le,mul_nonneg hq.le ht.le]
  have hstep : (1+4*fine112 q ℓ)*exp y ≤ 1+(F+(D:ℝ)*δ)*exp y := by
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [←exp_add,neg_add_cancel,exp_zero] at h₁
    have h₂ : y ≤ (D:ℝ)*(a*c+δ) := mul_le_mul_of_nonneg_left hm' hD.le
    unfold F
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (exp_pos y).le]
  have hid : exp ((D:ℝ)*(1-a-c+m-1)) = A*exp y := by
    unfold A y
    rw [←exp_add,←exp_add]
    congr 1
    ring
  rw [hid]
  calc
    _ = ((D:ℝ)*δ*A)*((1+4*fine112 q ℓ)*exp y) := by ring
    _ ≤ ((D:ℝ)*δ*A)*(1+(F+(D:ℝ)*δ)*exp y) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (D:ℝ)*δ*A + ((D:ℝ)*A*exp y*F)*δ + ((D:ℝ)^2*A*exp y)*δ^2 := by ring
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlin hδ))
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.positive_cost113
