module
public import Setup91

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Real

/-- In the transition band the scale of the coverage slope is quadratic
in the logarithm of the degree. -/
theorem band_scale {d Q ℓ D : ℝ} (hd : 0 < d) (hQ : 2 ≤ Q)
    (hl : 0 < ℓ) (he : exp ℓ = d) (hsize : 10*d ≤ Q^2-1)
    (hh : Q+1 ≤ d)
    (hband : |d/(Q+1) - (ℓ - 2*log ℓ + log 2)| ≤ 1/10)
    (hD : d*exp (-(d-1)/(Q-1)) ≤ D ∧ D ≤ d*exp (-(d-1)/Q)) :
    ℓ^2/4 ≤ D ∧ D ≤ ℓ^2 := by
  have hq0 : 0 < Q := by linarith
  have hqm : 0 < Q-1 := by linarith
  have hqp : 0 < Q+1 := by linarith
  have hleft : (d-1)/(Q-1) ≤ d/(Q+1)+1/5 := by
    field_simp
    linarith only [hsize, hQ]
  have hright : d/(Q+1) ≤ (d-1)/Q := by
    rw [div_le_div_iff₀ hqp hq0]
    linarith only [hh]
  let L := ℓ - 2*log ℓ + log 2
  have hbase : d * exp (-L) = ℓ^2/2 := by
    unfold L
    rw [show -(ℓ - 2*log ℓ + log 2) = 2*log ℓ - log 2 - ℓ by ring,
      exp_sub, exp_sub, exp_log (by norm_num : (0 : ℝ) < 2), two_mul (log ℓ), exp_add,
      exp_log hl, he, ← sq]
    field_simp
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hband
  have hlo : (1:ℝ)/2 ≤ exp (-(3/10)) := by
    linarith only [add_one_le_exp (-(3/10))]
  have hhi : exp (1/10) ≤ 2 := by
    have h := add_one_le_exp (-(1/10))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
    linarith only [h]
  constructor
  · refine le_trans ?_ hD.1
    calc
      ℓ^2/4 = d * exp (-L) * (1/2) := by rw [hbase]; ring
      _ ≤ d * exp (-L) * exp (-(3/10)) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = d * exp (-L + -(3/10)) := by rw [exp_add, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        apply exp_le_exp.mpr
        unfold L
        rw [neg_div]
        linarith only [hb₂, hleft]
  · refine hD.2.trans ?_
    calc
      _ ≤ d * exp (-L + 1/10) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        apply exp_le_exp.mpr
        unfold L
        rw [neg_div]
        linarith only [hb₁, hright]
      _ = d * exp (-L) * exp (1/10) := by rw [exp_add, mul_assoc]
      _ ≤ d * exp (-L) * 2 := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = ℓ^2 := by rw [hbase]; ring

end PaperB.Penalty87
#print axioms PaperB.Penalty87.band_scale
