module
public import ThetaSmall116

@[expose] public section

/-! A scalar sufficient condition for the two smallness tests in
the moment calculation. Applying it to the nonconstant spectrum
requires the separate transition operator argument. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1300000
variable {d q : ℕ} {ℓ r u : ℝ}

theorem Scale.square116 (H : Scale d q ℓ r)
    (hu : u ^ 2 ≤ ((1+|theta116 d (q-1)|) / ((q:ℝ)-1))*u + |theta116 d (q-1)|) :
    (d:ℝ)*(|theta116 d (q-1)|+u^2) ≤ 124*ℓ^2/q ∧ 124*ℓ^2/q < 1/8 := by
  let t := |theta116 d (q-1)|
  obtain ⟨h₁,h₂⟩ := H.theta116_small
  have h₃ : t ≤ 1 := by
    have hd : 1 ≤ (d:ℝ) := by linarith only [H.many,H.dp]
    have h := le_mul_of_one_le_left (abs_nonneg (theta116 d (q-1))) hd
    unfold t
    linarith only [h,h₁,h₂]
  let a := (1+t)/((q:ℝ)-1)
  have hp := H.qp
  have ha : a ≤ 4/q := by
    have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
    unfold a
    rw [div_le_div_iff₀ hq hp]
    linarith only [mul_le_mul_of_nonneg_right h₃ hp.le,H.many]
  have ha' : 0 ≤ a := by
    have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
    unfold a t
    positivity
  have hsq : u^2 ≤ (4/(q:ℝ))^2 + 2*t := by
    change u^2 ≤ a*u+t at hu
    linarith only [hu,sq_nonneg (a-u),pow_le_pow_left₀ ha' ha 2]
  have hd : (d:ℝ) * (4/(q:ℝ))^2 ≤ 16*ℓ^2/q := by
    have hr : r ≤ ℓ^2 := H.high.trans (by nlinarith only [H.lp])
    rw [H.eqn,show r*q*(4/(q:ℝ))^2 = 16*r/q by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith only [hr]) hp.le
  have he : 124*ℓ^2/q = 3*(36*ℓ^2/q) + 16*ℓ^2/q := by ring
  refine ⟨?_,?_⟩
  · change (d:ℝ)*t ≤ _ at h₁
    change (d:ℝ)*(t+u^2) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) d),h₁,hd,he]
  rw [show 124*ℓ^2/q = (31/9)*(36*ℓ^2/q) by ring]
  linarith only [h₂]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.square116
