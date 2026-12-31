module
public import Author109
public import Regular109
public import Gap108

@[expose] public section

/-! Lower bounds for the individual Poisson hit factors. The normalization
error enters multiplicatively in the mean missing probability. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {ℓ r : ℝ}

/-- Estimate a hit using the tangent inequality, and then the logarithm
inequality at the reciprocal of the hit probability. -/
theorem hit_lower109 {x ε : ℝ} (hε : ε ≤ 1/1000)
    (hr : exp (-r) ≤ 4*ε) (hx : r-51*ε ≤ x) :
    exp (-(exp (-r)*(1+200*ε))) ≤ PaperB.OneColumn.hit x := by
  let z := exp (-x)
  let e := exp (-r)
  have hz : 0 ≤ z := (exp_pos _).le
  have he : 0 ≤ e := (exp_pos _).le
  have hε₀ : 0 ≤ ε := by linarith only [hr,exp_pos (-r)]
  have h₁ : z*(1-51*ε) ≤ e := by
    exact (mul_le_mul_of_nonneg_left
      (show 1-51*ε ≤ 1+(-r- -x) by linarith only [hx]) hz).trans
        (PaperB.OneColumn.tangent (-x) (-r))
  have h₂ : z ≤ 2*e := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hε hz,hz]
  have h₃ : z ≤ 8*ε := h₂.trans (by unfold e; linarith only [hr])
  have h₄ : z ≤ e*(1+102*ε) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hε₀]
  have h₅ : z*(1+200*ε) ≤ 16*ε := by
    linarith only [h₃,mul_le_mul_of_nonneg_left hε hz,hz]
  have h₆ : z ≤ e*(1+200*ε)*(1-z) := by
    linarith only [h₄,mul_le_mul_of_nonneg_left h₅ he,mul_nonneg he hε₀]
  have hpos : 0 < 1-z := by linarith only [h₃,hε]
  apply (le_log_iff_exp_le hpos).mp
  have hg := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at hg
  have hh := mul_le_mul_of_nonneg_right hg hpos.le
  rw [sub_mul,inv_mul_cancel₀ hpos.ne',one_mul] at hh
  change -(e*(1+200*ε)) ≤ log (1-z)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hh,h₆]

theorem Scale.baseline_mean109 (H : Scale d q ℓ r) {f : ℝ}
    (hf : 1-50*sourceTheta q ≤ (q:ℝ)*f) :
    r - 51*(ℓ*sourceTheta q) ≤ (1-sourceTheta q)*d*f := by
  obtain ⟨ht,ht',_⟩ := H.source_bounds
  have hr : 0 ≤ r := by linarith only [H.low]
  rw [H.eqn]
  linarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg (sub_nonneg.mpr ht') hr),
    mul_le_mul_of_nonneg_right H.high ht.le, mul_nonneg hr (sq_nonneg (sourceTheta q))]

theorem Scale.baseline_exp109 (H : Scale d q ℓ r) :
    exp (-r) ≤ 4*(ℓ*sourceTheta q) := by
  have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
  have hp := H.qp
  calc
    _ ≤ 4*ℓ/(q:ℝ) := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact H.upper)
    _ = 4*ℓ*(1/(q:ℝ)) := by ring
    _ ≤ 4*ℓ*sourceTheta q := mul_le_mul_of_nonneg_left H.theta109.1 (by positivity)
    _ = _ := mul_assoc _ _ _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.hit_lower109
#print axioms PaperB.Overlap107.Scale.baseline_mean109
#print axioms PaperB.Overlap107.Scale.baseline_exp109
