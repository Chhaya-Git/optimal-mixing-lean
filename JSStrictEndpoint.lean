module
public import JSStrictBounds

@[expose] public section

/-! Take the tangent of the edge logarithm at the permutation table.
Its value preserves the exact first-moment exponent of proper colourings. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

variable {d q : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

theorem endpoint_log157 {z : ℝ} (hq : 2 < (q:ℝ)) (hz : 0 ≤ z) :
    log (1 + z/((q:ℝ)-1)^2) + log (1-1/(q:ℝ)) ≤
      (z-((q:ℝ)-1))/((q:ℝ)*((q:ℝ)-1)) := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have hQ : 0 < (q:ℝ)-1 := by linarith only [hq]
  have h₁ : 0 < 1 + z/((q:ℝ)-1)^2 := by positivity
  have h₂ : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith only [hq]))
  rw [←log_mul h₁.ne' h₂.ne']
  refine (log_le_sub_one_of_pos (mul_pos h₁ h₂)).trans_eq ?_
  field_simp
  ring

theorem endpoint_slope157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    (q:ℝ)*log q/((q:ℝ)-1) - (d:ℝ)/(2*((q:ℝ)-1)) ≤ 1/400 := by
  have H := coreWide hl h.1
  have hp := H.qp
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h₁ : 2*log (q:ℝ) ≤ (d:ℝ)/q + 1/1000 :=
    h.2.1.le.trans (add_le_add le_rfl (tiny_power157 hl h))
  have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h₂
  field_simp
  linarith only [h₂,H.many]

theorem endpoint_tangent157 {z : ℝ} (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hz : 0 ≤ z) (hz' : z ≤ (q:ℝ)-1) :
    (q:ℝ)*((d:ℝ)/2)*log (1 + z/((q:ℝ)-1)^2) ≤
      (q:ℝ)*log q/((q:ℝ)-1)*z - q*allRate148 d q + ((q:ℝ)-1-z)/400 := by
  have H := coreWide hl h.1
  have hp := H.qp
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h₁ := mul_le_mul_of_nonneg_left (endpoint_log157 (q:=q)
    (by linarith only [H.many]) hz) (show 0 ≤ (q:ℝ)*((d:ℝ)/2) by positivity)
  rw [show (q:ℝ)*((d:ℝ)/2)*((z-((q:ℝ)-1))/((q:ℝ)*((q:ℝ)-1))) =
    (d:ℝ)/(2*((q:ℝ)-1))*(z-((q:ℝ)-1)) by field_simp] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (endpoint_slope157 hl h) (sub_nonneg.mpr hz')
  have h₃ := div_mul_cancel₀ ((q:ℝ)*log q) hQ.ne'
  unfold allRate148
  linarith only [h₁,h₂,h₃]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.endpoint_log157
#print axioms PaperB.Overlap107.endpoint_slope157
#print axioms PaperB.Overlap107.endpoint_tangent157
