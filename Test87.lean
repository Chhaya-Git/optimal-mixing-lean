module
public import Small87

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Real Finset PaperB.Draw84

theorem pay_large {d Q : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : scaleD d Q / Q ≤ 1/20)
    {h x y S : ℝ} (hh : 4 ≤ h) (hx : (d:ℝ)/Q+h ≤ d*x)
    (hy : y ≤ x) (hS : scaleD d Q ≤ S) :
    stepCost d Q + S / Q + strength d Q h * y ≤ S * x := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hh0 : 0 < h := by linarith
  have hA : 0 < (d:ℝ)/Q+h := by positivity
  have hv : 0 ≤ 1-1/(Q:ℝ) := sub_nonneg.mpr ((div_le_one hq0).mpr (by linarith))
  have hD : 0 ≤ scaleD d Q := mul_nonneg hd0.le (pow_nonneg hv _)
  have hb : stepCost d Q ≤ 2 * (1-1/(Q:ℝ))^(d-1) := by
    unfold stepCost
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (show 1+10*(scaleD d Q / Q) ≤ 2 by linarith)
      (pow_nonneg hv d)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hv (by simp) (Nat.sub_le d 1)) (by norm_num))
  have hdx : 4 ≤ (d:ℝ) * (x-1/(Q:ℝ)) := by
    rw [mul_sub,mul_one_div]; linarith only [hx,hh]
  have hdx0 : 0 ≤ x-1/(Q:ℝ) :=
    nonneg_of_mul_nonneg_right (by linarith only [hdx] : 0 ≤ (d:ℝ)*(x-1/(Q:ℝ))) hd0
  have hc : stepCost d Q ≤ scaleD d Q * (x-1/(Q:ℝ))/2 := by
    unfold scaleD
    linarith only [hb, mul_le_mul_of_nonneg_right hdx (pow_nonneg hv (d-1))]
  have hhx : h / ((d:ℝ)/Q+h) * x ≤ x - 1/(Q:ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    have h' := div_le_div_of_nonneg_right hx hq0.le
    linear_combination h'
  have hθ : 0 ≤ strength d Q h := div_nonneg
    (mul_nonneg hD (div_nonneg hh0.le hA.le)) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hhx hD
  have h2 := mul_le_mul_of_nonneg_right hS hdx0
  have h3 := mul_le_mul_of_nonneg_left hy hθ
  unfold strength at h3 ⊢
  rw [show S / Q = S * (1/(Q:ℝ)) by ring]
  linarith only [hc,h1,h2,h3]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite version of the row test in §7 with explicit numerical margins.
K keeps exactly the labels with d v_i ≤ d/Q+h. There is no requirement
that the target masses inside a row are close to uniform. -/
theorem row_test (v u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hs : ∑ i, v i = 1) (R : Finset α) {d Q : ℕ}
    (hr : R.card ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/20)
    {h : ℝ} (hh : 4 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hwin : h*exp (4*h/3) ≤ (d:ℝ)/Q+h)
    (hne : (R.filter (fun i => d*v i ≤ (d:ℝ)/Q+h)).Nonempty)
    (hpos : 0 < tiltedHit v u d R) :
    log (tiltedHit v u d R) ≤ log (p d Q) +
      ((Q:ℝ)-R.card) * (stepCost d Q +
        scaleD d Q * (1+10*(scaleD d Q / Q)) / Q) -
      scaleD d Q * (1-∑ i ∈ R, v i) - strength d Q h * ∑ i ∈ R, u i := by
  let K := R.filter (fun i => d*v i ≤ (d:ℝ)/Q+h)
  have hK : K ⊆ R := filter_subset _ _
  obtain ⟨hlo,hhi,_⟩ := raw_row_log v u hu hv hs R K hK hne
    ((card_le_card hK).trans hr) hQ hd ht hpos
  have small (i) (hi : i ∈ K) := pay_small hQ hd hh hcut hwin (mem_filter.mp hi).2
  have large (i) (hi : i ∈ R \ K) := by
    have hbig : (d:ℝ)/Q+h ≤ d*v i := le_of_not_ge (fun hzim =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hzim⟩))
    exact pay_large hQ hd ht hh hbig (hv i) hlo
  apply (finite_row v u hu hv hs R K hK hne hr hQ hd ht hpos _ small large).trans
  have hM : 0 ≤ 1-∑ i ∈ R, v i := sub_nonneg.mpr
    ((sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun i _ _ => (hu i).trans (hv i))).trans_eq hs)
  have hJ : 0 ≤ (Q:ℝ)-R.card := sub_nonneg.mpr (by exact_mod_cast hr)
  exact sub_le_sub (sub_le_sub
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hhi (Nat.cast_nonneg Q))) hJ))
    (mul_le_mul_of_nonneg_right hlo hM)) le_rfl

end PaperB.Penalty87
#print axioms PaperB.Penalty87.pay_large
#print axioms PaperB.Penalty87.row_test
