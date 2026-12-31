module
public import Axis113

@[expose] public section

/-! Numerical estimates for a single axis of the signed baseline.
The slope is measured in the scaled probability (q−1)p. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q D : ℕ} {ℓ r : ℝ}

theorem Scale.axis_upper113 (H : Scale D q ℓ r) {p : ℝ} (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) : exp (-(D:ℝ)*p) ≤ 8*ℓ/q := by
  have hr : 0 ≤ r := by linarith only [H.low]
  have h₀ : -1/2 ≤ (D:ℝ)*p-r := by
    rw [H.eqn]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hr,mul_nonneg hr hp,
      H.tiny112.1,mul_le_mul_of_nonneg_right H.high H.tol_bounds.1.le]
  have h₁ : 1/2 ≤ exp ((D:ℝ)*p-r) :=
    by linarith only [h₀,add_one_le_exp ((D:ℝ)*p-r)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos (-(D:ℝ)*p)).le
  rw [←exp_add,show -(D:ℝ)*p+((D:ℝ)*p-r) = -r by ring] at h₂
  apply (le_div_iff₀ H.qp).mpr
  linarith only [H.upper,mul_le_mul_of_nonneg_right h₂ H.qp.le]

theorem Scale.axis_bound113 (H : Scale D q ℓ r) {p : Fin q → ℝ} (hp : Law p)
    {I : Finset (Fin q)} (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) (i : Fin q) :
    0 ≤ axis113 D I p i ∧ axis113 D I p i ≤ 8*ℓ/q := by
  have hl : 0 < ℓ := by linarith only [H.lp]
  unfold axis113
  split
  · next hi => exact ⟨(exp_pos _).le,H.axis_upper113 (hp.nn i) (hg i hi)⟩
  exact ⟨le_rfl,by positivity⟩

private theorem exp_delta113 {x y B : ℝ} (hx : exp x ≤ B) (hy : exp y ≤ B) :
    |exp x - exp y| ≤ B*|x-y| := by
  have h (a b : ℝ) (ha : exp a ≤ B) : exp a-exp b ≤ B*|a-b| := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [←exp_add,add_sub_cancel] at he
    linarith only [he,mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (exp_pos a).le,
      mul_le_mul_of_nonneg_right ha (abs_nonneg (a-b))]
  exact abs_le.mpr ⟨by linarith only [h y x hy,congrArg (B * ·) (abs_sub_comm x y)],h x y hx⟩

theorem Scale.axis_lip113 (H : Scale D q ℓ r) {p : ℝ} (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    |exp (-(D:ℝ)*p)-exp (-(D:ℝ)/((q:ℝ)-1))| ≤ lineFactor111 q ℓ * |((q:ℝ)-1)*p-1| := by
  have hq := H.qp
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hu : exp (-(D:ℝ)/((q:ℝ)-1)) ≤ 8*ℓ/q := by
    rw [←mul_one_div]
    apply H.axis_upper113 (by positivity)
    rw [mul_div_cancel₀ _ hQ.ne',sub_self,abs_zero]
    exact H.tol_bounds.1.le
  have hd : (D:ℝ)/((q:ℝ)-1) ≤ 2*ℓ := by
    rw [div_le_iff₀ hQ,H.eqn]
    linarith only [mul_le_mul_of_nonneg_right H.high hq.le,mul_le_mul_of_nonneg_left H.many hl.le,hl]
  have h := exp_delta113 (H.axis_upper113 hp hg) hu
  rw [show -(D:ℝ)*p - -(D:ℝ)/((q:ℝ)-1) =
      -((D:ℝ)/((q:ℝ)-1))*(((q:ℝ)-1)*p-1) by field_simp; ring,
    abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ (D:ℝ)/((q:ℝ)-1) by positivity),←mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ 8*ℓ/(q:ℝ) by positivity)).trans ?_
  unfold lineFactor111
  field_simp
  norm_num

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.axis_upper113
#print axioms PaperB.Overlap107.Scale.axis_bound113
#print axioms PaperB.Overlap107.Scale.axis_lip113
