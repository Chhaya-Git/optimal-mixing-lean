module
public import RowBound87

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Real Finset PaperB.Draw84

theorem scale_nonneg {Q : ℕ} (hQ : 2 ≤ Q) (d : ℕ) : 0 ≤ scaleD d Q := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (sub_nonneg.mpr ((div_le_one hq0).mpr (by linarith))) _)

/-- Cost per deleted label, in units of the exact scale D divided by Q. -/
theorem step_margin {d Q : ℕ} (hQ : 2 ≤ Q)
    (hA : 200 ≤ (d:ℝ)/Q) (ht : scaleD d Q / Q ≤ 1/1000) :
    stepCost d Q + scaleD d Q * (1+10*(scaleD d Q / Q)) / Q ≤
      (102/100)*(scaleD d Q / Q) := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have hv : 0 ≤ 1-1/(Q:ℝ) := sub_nonneg.mpr ((div_le_one hq0).mpr (by linarith))
  have hr := pow_nonneg hv (d-1)
  have hb : stepCost d Q ≤ 2 * (1-1/(Q:ℝ))^(d-1) := by
    unfold stepCost
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (show 1+10*(scaleD d Q / Q) ≤ 2 by linarith)
      (pow_nonneg hv d)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hv (by simp) (Nat.sub_le d 1)) (by norm_num))
  have hc : stepCost d Q ≤ (1/100)*(scaleD d Q / Q) := by
    have ha := mul_le_mul_of_nonneg_right hA hr
    unfold scaleD
    rw [mul_comm (d:ℝ), mul_div_assoc]
    linarith only [hb,ha]
  have hS := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1+10*(scaleD d Q / Q) ≤ 101/100 by linarith)
      (scale_nonneg hQ d)) hq0.le
  linear_combination hc + hS

/-- Explicit margin for the §7 average over source rows. w is their
mass, b the mass of the exterior and f the flexible target mass.
The parameters e₁ and e₂ are errors in the two directed incidences.
For the unpenalised test, set all flexible variables and e₂ to zero. -/
theorem summed_margin {d Q : ℕ} (hQ : 2 ≤ Q)
    (hA : 200 ≤ (d:ℝ)/Q) (ht : scaleD d Q / Q ≤ 1/1000)
    {j h w b f e₁ e₂ ext flex : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hroom : j / Q ≤ 81/100*b)
    (hext : w*b - e₁ ≤ ext) (hflex : w*f - e₂ ≤ flex) :
    rowExponent d Q h (w*j) ext flex ≤
      -(17/100) * scaleD d Q * w * b - strength d Q h * w * f +
        scaleD d Q * e₁ + strength d Q h * e₂ := by
  have hD := scale_nonneg hQ d
  have hθ : 0 ≤ strength d Q h := by unfold strength; positivity
  have hj' := mul_le_mul_of_nonneg_left (step_margin hQ hA ht) (mul_nonneg hw hj)
  have hroom' := mul_le_mul_of_nonneg_left hroom (mul_nonneg hw hD)
  have he := mul_le_mul_of_nonneg_left hext hD
  have hf := mul_le_mul_of_nonneg_left hflex hθ
  have hx := mul_nonneg (mul_nonneg hw hD) hb
  unfold rowExponent
  linear_combination hj' + (102/100)*hroom' + he + hf + (19/5000)*hx
end PaperB.Penalty87
#print axioms PaperB.Penalty87.step_margin
#print axioms PaperB.Penalty87.summed_margin
