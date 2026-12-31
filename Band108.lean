module
public import Overlap107

@[expose] public section

/-! Quantitative scale bounds for the isolation window.
We retain the two-sided estimate for the coupon mean used in the manuscript. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1200000

theorem band_rate108 {r ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10) :
    997/1000 * ℓ ≤ r ∧ r ≤ ℓ ∧ log ℓ ≤ ℓ/1000 := by
  have hℓ : 0 < ℓ := by linarith
  have hlog : log ℓ ≤ ℓ/1000 := by
    have h₁ := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h₁
    linarith only [h₁,hl,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  have h₁ : 1 ≤ log ℓ := (le_log_iff_exp_le hℓ).mpr
    (by linarith only [hl,exp_one_lt_d9])
  obtain ⟨h₂,h₃⟩ := abs_le.mp hb
  exact ⟨by linarith only [hl,hlog,h₂,log_nonneg (by norm_num : (1:ℝ) ≤ 2)],
    by linarith only [h₁,h₃,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)],hlog⟩

/-- The bounds on the mean follow directly from 1+t ≤ exp(t),
applied to the displacement and its negative. -/
theorem band_mass108 {q r ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (he : exp ℓ = r*q) (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10) :
    44/100 * ℓ ≤ q*exp (-r) ∧ q*exp (-r) ≤ 56/100 * ℓ := by
  have hℓ : 0 < ℓ := by linarith
  obtain ⟨hr,hR,_⟩ := band_rate108 hl hb
  have hr' : 0 < r := by linarith
  let t := ℓ - r + log 2 - 2*log ℓ
  have ht : 9/10 ≤ exp t := by
    refine le_trans ?_ (add_one_le_exp t)
    unfold t
    linarith only [(abs_le.mp hb).2]
  have ht' : 9/10 ≤ exp (-t) := by
    refine le_trans ?_ (add_one_le_exp (-t))
    unfold t
    linarith only [(abs_le.mp hb).1]
  have hu := mul_le_mul_of_nonneg_right ht' (exp_pos t).le
  rw [←exp_add,neg_add_cancel,exp_zero] at hu
  have heq : ℓ^2 * exp t = 2 * r * (q*exp (-r)) := by
    have h : exp (2*log ℓ) = ℓ^2 := by
      rw [two_mul,exp_add,exp_log hℓ,sq]
    rw [←h,←exp_add,show 2*log ℓ + t = ℓ + -r + log 2 by unfold t;ring,
      exp_add,exp_log (by norm_num : (0:ℝ) < 2),exp_add,he]
    ring
  constructor
  · apply le_of_mul_le_mul_left _ hr'
    linarith only [heq,mul_le_mul_of_nonneg_left ht (sq_nonneg ℓ),
      mul_le_mul_of_nonneg_right hR hℓ.le,sq_nonneg ℓ]
  · apply le_of_mul_le_mul_left _ hr'
    linarith only [heq,mul_le_mul_of_nonneg_left hu (sq_nonneg ℓ),
      mul_le_mul_of_nonneg_right hr hℓ.le,sq_nonneg ℓ]

theorem band108 {d q : ℕ} {r ℓ : ℝ} (hq : 3 ≤ q) (hl : 10^36 ≤ ℓ)
    (he : ℓ = log (d:ℝ)) (hr : r = (d:ℝ)/q)
    (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10) :
    (100:ℝ)^8 ≤ q ∧ 300 ≤ r ∧ (d:ℝ) = r*q ∧ r ≤ ℓ ∧
    ℓ/2 ≤ log (q:ℝ) ∧ log (q:ℝ) ≤ ℓ ∧
    ℓ ≤ 25*((q:ℝ)*exp (-r)) ∧ (q:ℝ)*exp (-r) ≤ 4*ℓ := by
  obtain ⟨h₁,h₂,h₃⟩ := band_rate108 hl hb
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 300 ≤ r := by linarith
  have hu : 0 < r := by linarith
  have hd : (d:ℝ) = r*q := ((eq_div_iff hq'.ne').mp hr).symm
  have hd' : 0 < (d:ℝ) := hd.symm ▸ mul_pos hu hq'
  have hz : exp ℓ = r*q := by rw [he,exp_log hd',hd]
  obtain ⟨h₄,h₅⟩ := band_mass108 hl hz hb
  rw [hd,log_mul hu.ne' hq'.ne'] at he
  have hlow : ℓ/2 ≤ log (q:ℝ) := by
    linarith only [hl,he,h₃,log_le_log hu h₂]
  have hhigh : log (q:ℝ) ≤ ℓ := by
    linarith only [he,log_nonneg (by linarith only [hr'] : 1 ≤ r)]
  refine ⟨?_,hr',hd,h₂,hlow,hhigh,by linarith only [hl,h₄],by linarith only [hl,h₅]⟩
  rw [←log_le_log_iff (by norm_num) hq',log_pow]
  push_cast
  linarith only [hl,hlow,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.band_rate108
#print axioms PaperB.Overlap107.band_mass108
#print axioms PaperB.Overlap107.band108
