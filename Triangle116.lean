module
public import TriangleExpand116

@[expose] public section

/-! For M = q exp(-r) the triangle factor minus one, multiplied by q²,
equals 3M-1 up to an explicit additive error 2000ℓ³/q. In particular
the correction is positive and its relative error from 3M/q² is
bounded by 10/ℓ. No eigenvalue or matrix hypotheses enter here. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1800000
variable {d q : ℕ} {ℓ r : ℝ}
namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem triangle_estimate116 :
    |(q:ℝ)^2 * ((1-1/((q:ℝ)-1)^2)*(1-theta116 d (q-1))^3-1) -
      (3*((q:ℝ)*exp (-r))-1)| ≤ 2000*ℓ^3/q := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h₁ : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  let t := -theta116 d (q-1)
  have ht : 0 ≤ t := (neg_pos.mpr (theta_neg116 (by omega) (by omega))).le
  have hz : t ≤ 1 := by
    have h : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
    have h' : |theta116 d (q-1)| ≤ 3/100 :=
      (le_mul_of_one_le_left (abs_nonneg _) h).trans
        (H.theta116_small.1.trans H.theta116_small.2)
    exact (neg_le_abs _).trans (h'.trans (by norm_num))
  have hh : 600*ℓ^3/q ≤ 1 := (div_le_one hq).mpr (by
    linarith only [H.triangle_small116,show 0 < ℓ^3 by positivity])
  have hm : (q:ℝ)^2*t ≤ 5*ℓ := by
    unfold t
    linarith only [(abs_le.mp H.theta_scaled116).2,H.upper,hh,H.lp]
  have ha := triangle_expansion116 (by linarith only [H.many] : (100:ℝ) ≤ q)
    H.lp ht hz hm
  have hb := mul_le_mul_of_nonneg_left H.theta_scaled116 (show (0:ℝ) ≤ 3 by norm_num)
  rw [←abs_of_pos (show (0:ℝ) < 3 by norm_num),←abs_mul] at hb
  norm_num only [abs_of_pos (show (0:ℝ) < 3 by norm_num)] at hb
  change |(q:ℝ)^2*((1-1/((q:ℝ)-1)^2)*(1+t)^3-1) -
    (3*((q:ℝ)*exp (-r))-1)| ≤ _
  rw [show (q:ℝ)^2*((1-1/((q:ℝ)-1)^2)*(1+t)^3-1) - (3*((q:ℝ)*exp (-r))-1) =
      ((q:ℝ)^2*((1-1/((q:ℝ)-1)^2)*(1+t)^3-1) - (3*(q:ℝ)^2*t-1)) +
      3*((q:ℝ)^2*t-q*exp (-r)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [show 0 < ℓ^3 by positivity]) hq.le

theorem triangle_relative116 :
    |((1-1/((q:ℝ)-1)^2)*(1-theta116 d (q-1))^3-1) /
      (3*((q:ℝ)*exp (-r))/(q:ℝ)^2) - 1| ≤ 10/ℓ := by
  let δ := (1-1/((q:ℝ)-1)^2)*(1-theta116 d (q-1))^3-1
  let M := (q:ℝ)*exp (-r)
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hm : 0 < M := mul_pos hq (exp_pos _)
  have hsmall : 2000*ℓ^3/q ≤ 1/5 := (div_le_iff₀ hq).mpr (by
    linarith only [H.triangle_small116,show 0 < ℓ^3 by positivity])
  have he : |(q:ℝ)^2*δ-(3*M-1)| ≤ 1/5 := H.triangle_estimate116.trans hsmall
  have hc : |(q:ℝ)^2*δ-3*M| ≤ 6/5 := by
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1],by linarith only [(abs_le.mp he).2]⟩
  change |δ / (3*M/(q:ℝ)^2) - 1| ≤ _
  rw [show δ / (3*M/(q:ℝ)^2) - 1 = ((q:ℝ)^2*δ-3*M)/(3*M) by field_simp,
    abs_div,abs_of_pos (show 0 < 3*M by positivity),div_le_div_iff₀ (by positivity) hl]
  have hM : ℓ ≤ 25*M := H.lower
  linarith only [mul_le_mul_of_nonneg_right hc hl.le,hM]

theorem triangle_pos116 :
    0 < (1-1/((q:ℝ)-1)^2)*(1-theta116 d (q-1))^3-1 := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have he : 10/ℓ < 1 := (div_lt_one hl).mpr (by linarith only [H.big])
  apply (div_pos_iff_of_pos_right (show 0 < 3*((q:ℝ)*exp (-r))/(q:ℝ)^2 by positivity)).mp
  linarith only [he,(abs_le.mp H.triangle_relative116).1]

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.triangle_estimate116
#print axioms PaperB.Overlap107.Scale.triangle_relative116
#print axioms PaperB.Overlap107.Scale.triangle_pos116
