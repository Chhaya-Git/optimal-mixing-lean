module
public import Triangle116

@[expose] public section

/-! The estimate is uniform for sequences in the band. In fact, after
multiplication by q², subtracting 3M leaves a limit of -1. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000
variable {d q : ℕ} {ℓ r : ℝ}

theorem Scale.triangle_remainder116 (H : Scale d q ℓ r) :
    120*ℓ^2/q ≤ 1/ℓ ∧ 2000*ℓ^3/q ≤ 1/ℓ := by
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h := log_le_sub_one_of_pos (show 0 < ℓ/100 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  have hr : 2000*ℓ^4 ≤ (q:ℝ) := by
    rw [←log_le_log_iff (by positivity) H.qp,log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [h,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num),
      log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  constructor
  · rw [div_le_div_iff₀ H.qp hl]
    linarith only [H.triangle_small116,show 0 < ℓ^3 by positivity]
  rw [div_le_div_iff₀ H.qp hl]
  linarith only [hr]

section Limits
variable {α : Type*} {L : Filter α} {D Q : α → ℕ} {ell dens : α → ℝ}

theorem scale_log_tendsto116 (hd : Tendsto D L atTop)
    (h : ∀ᶠ i in L, Scale (D i) (Q i) (ell i) (dens i)) :
    Tendsto ell L atTop := by
  apply tendsto_atTop.mpr
  intro C
  let B := max C 1
  have hb : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  have hd' : Tendsto (fun i => (D i:ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hd
  filter_upwards [h,hd'.eventually (eventually_gt_atTop (B*exp B))] with i hi hi'
  by_contra! he
  have hiB : ell i ≤ B := he.le.trans (le_max_left _ _)
  exact hi'.not_ge (hi.eqn.le.trans (mul_le_mul (hi.high.trans hiB)
    ((log_le_iff_le_exp hi.qp).mp (hi.loghi.trans hiB)) hi.qp.le hb))

private theorem small_error116 {z : α → ℝ} (hl : Tendsto ell L atTop)
    {c a : ℝ} (h : ∀ᶠ i in L, |z i-a| ≤ c / ell i) : Tendsto z L (nhds a) := by
  have hc : Tendsto (fun i => c / ell i) L (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using (hl.inv_tendsto_atTop.const_mul c)
  have hh : Tendsto (fun i => a-c/ell i) L (nhds a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=a)).sub hc
  have hh' : Tendsto (fun i => a+c/ell i) L (nhds a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=a)).add hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hh'
    (h.mono fun _ hi => by linarith only [(abs_le.mp hi).1])
    (h.mono fun _ hi => by linarith only [(abs_le.mp hi).2])

theorem theta_asymptotic116 (hd : Tendsto D L atTop)
    (h : ∀ᶠ i in L, Scale (D i) (Q i) (ell i) (dens i)) :
    Tendsto (fun i => ((Q i:ℝ)-2)*(-theta116 (D i) (Q i-1))/exp (-dens i)) L (nhds 1) :=
  small_error116 (c:=1) (scale_log_tendsto116 hd h)
    (h.mono fun _ hi => hi.theta_band116.trans hi.triangle_remainder116.1)

theorem triangle_asymptotic116 (hd : Tendsto D L atTop)
    (h : ∀ᶠ i in L, Scale (D i) (Q i) (ell i) (dens i)) :
    Tendsto (fun i =>
      ((1-1/((Q i:ℝ)-1)^2)*(1-theta116 (D i) (Q i-1))^3-1) /
        (3*((Q i:ℝ)*exp (-dens i))/(Q i:ℝ)^2)) L (nhds 1) :=
  small_error116 (c:=10) (scale_log_tendsto116 hd h)
    (h.mono fun _ hi => hi.triangle_relative116)

theorem triangle_second116 (hd : Tendsto D L atTop)
    (h : ∀ᶠ i in L, Scale (D i) (Q i) (ell i) (dens i)) :
    Tendsto (fun i => (Q i:ℝ)^2 *
      ((1-1/((Q i:ℝ)-1)^2)*(1-theta116 (D i) (Q i-1))^3-1) -
        3*((Q i:ℝ)*exp (-dens i))) L (nhds (-1)) := by
  apply small_error116 (c:=1) (scale_log_tendsto116 hd h)
  filter_upwards [h] with i hi
  rw [show ∀ x y : ℝ, x-y-(-1) = x-(y-1) from fun _ _ => by ring]
  exact hi.triangle_estimate116.trans hi.triangle_remainder116.2

end Limits
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.triangle_remainder116
#print axioms PaperB.Overlap107.scale_log_tendsto116
#print axioms PaperB.Overlap107.theta_asymptotic116
#print axioms PaperB.Overlap107.triangle_asymptotic116
#print axioms PaperB.Overlap107.triangle_second116
