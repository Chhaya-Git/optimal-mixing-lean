module
public import JSStrictBounds

@[expose] public section

/-! For small overlap the table entropy bonus dominates the error from
the covering bound and the error from linearising the edge exponent. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

variable {d q : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

theorem small_slope157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hm : (q:ℝ) * exp (-((d:ℝ)/q)) ≤ 3/(q:ℝ)) :
    (d:ℝ)*q/(2*((q:ℝ)-1)^2) + (q:ℝ)*exp (-((d:ℝ)/q)) + errS q ((d:ℝ)/q) <
      (q:ℝ)*log q/((q:ℝ)-1) - 16/(q:ℝ) + 1/400 := by
  have H := coreWide hl h.1
  have hp := H.qp
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have ha : log (q:ℝ) ≤ (q:ℝ)*log q/((q:ℝ)-1) := by
    rw [le_div_iff₀ hQ]
    linarith only [H.big]
  have hb : 3/(q:ℝ) + 16/(q:ℝ) ≤ 1/1000 := by
    rw [←add_div,div_le_iff₀ hp]
    linarith only [H.many]
  linarith only [ha,hb,hm,H.tangent,H.high,H.overlapError.1,H.err,
    H.overlapError.2.2,H.small_error,tiny_power157 hl h]

theorem Profile.small_linear157 (D : Profile x P) {M e : ℝ}
    (hm : 0 ≤ M) (hc : Coarse x P M e) :
    (q:ℝ) * (phi x P - 2*Draw84.rate d q) ≤
      -((q:ℝ)*info x) + ((d:ℝ)*q/(2*((q:ℝ)-1)^2) + M + e) * dev x := by
  have hq : 0 < (q:ℝ) := by linarith only [size D.bal]
  have ht := mul_le_mul_of_nonneg_left (star_le D.bal) (div_nonneg hm hq.le)
  have hu : phi x P - 2*Draw84.rate d q ≤
      -info x + (d:ℝ)/2*(dev x/((q:ℝ)-1)^2) + M/q * dev x + e*(dev x/q) := by
    unfold Coarse at hc
    linarith only [D.linear,hc,ht]
  refine (mul_le_mul_of_nonneg_left hu hq.le).trans_eq ?_
  rw [mul_add,mul_add,mul_add,←mul_assoc (q:ℝ) (M/q),mul_div_cancel₀ _ hq.ne',
    mul_left_comm (q:ℝ) e,mul_div_cancel₀ _ hq.ne']
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size D.bal]
  field_simp
  ring

theorem Profile.strict_small157 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (h : nearColourability d q) (hm : (q:ℝ) * exp (-((d:ℝ)/q)) ≤ 3/(q:ℝ))
    (hr : 0 ≤ Draw84.rate d q) (ha : Aligned x) (he : sharpCost157 x)
    (hz : 0 < dev x) (hb : dev x ≤ ((q:ℝ)-1)/2) :
    phi x P < 2*Draw84.rate d q := by
  have H := coreWide hl h.1
  have hc := D.coarse108_wide H (fun i hi => (ha.diagonal i).mp hi) hr (H.covers113 D ha)
  have hu := D.small_linear157 (by positivity) hc
  have ht := mul_lt_mul_of_pos_right (small_slope157 hl h hm) hz
  apply lt_of_mul_lt_mul_left _ H.qp.le
  linarith only [hu,ht,he.small D.bal hb]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.small_slope157
#print axioms PaperB.Overlap107.Profile.small_linear157
#print axioms PaperB.Overlap107.Profile.strict_small157
