module
public import Center140

@[expose] public section

/-! The leading rate near the transition. Multiplying by 2r leaves
a squared difference and a mixed term, avoiding a series expansion
of the reciprocal. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1800000

theorem expand141 {ℓ r x : ℝ} (hl : 10^36 ≤ ℓ)
    (hr : r = ℓ - 2*log ℓ + log 2 + x) (hx : |x| ≤ 1/10) :
    |(ℓ - log r - r/2 - ℓ^2/(2*r)*exp (-x)) - (ℓ*x/2 - log ℓ)| ≤
      100*((log ℓ)^2/ℓ + ℓ*x^2) := by
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hlog : 1 ≤ log ℓ :=
    (le_log_iff_exp_le hℓ).mpr (by linarith only [hl,exp_one_lt_d9])
  obtain ⟨hlo,hhi,_⟩ := band_rate108 (r:=r) hl (by rw [hr,add_sub_cancel_left]; exact hx)
  have hp : 0 < r := by linarith only [hl,hlo]
  have hs : (ℓ-r)^2 ≤ 9*(log ℓ)^2 := by
    have h : ℓ-r ≤ 3*log ℓ := by
      linarith only [hr,hlog,(abs_le.mp hx).1,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hhi) h 2).trans_eq (by ring)
  have hu : r*(log ℓ - log r) ≤ 3*(log ℓ)^2 := by
    have h := log_le_sub_one_of_pos (div_pos hℓ hp)
    rw [log_div hℓ.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at h
    have h' := mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hlog)
    linarith only [h,h',hr,hlog,(abs_le.mp hx).1,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hz : 0 ≤ r*(log ℓ - log r) :=
    mul_nonneg hp.le (sub_nonneg.mpr (log_le_log hp hhi))
  have he : exp (-x) - (1-x) ≤ x^2 := by
    have h := exp_bound117 (t := -x) (by norm_num : (0:ℝ) < 1/2) le_rfl
      (by rw [abs_neg]; linarith only [hx])
    linarith only [h,sq_nonneg x]
  have he' : 0 ≤ exp (-x) - (1-x) := by linarith only [add_one_le_exp (-x)]
  let E := (ℓ - log r - r/2 - ℓ^2/(2*r)*exp (-x)) - (ℓ*x/2 - log ℓ)
  have hid : 2*r*E = 2*r*(log ℓ - log r) - (ℓ-r)^2 + ℓ*x*(ℓ-r) -
      ℓ^2*(exp (-x) - (1-x)) := by
    unfold E
    field_simp
    ring
  have hb : |2*r*E| ≤ 100*((log ℓ)^2 + ℓ^2*x^2) := by
    rw [hid]
    apply abs_le.mpr
    constructor
    · linarith only [hz,hs,sq_nonneg (ℓ*x + (ℓ-r)),
        mul_le_mul_of_nonneg_left he (sq_nonneg ℓ),sq_nonneg (log ℓ),sq_nonneg (ℓ*x)]
    linarith only [hu,sq_nonneg (ℓ*x - (ℓ-r)),sq_nonneg (ℓ-r),
      mul_nonneg (sq_nonneg ℓ) he',sq_nonneg (log ℓ),sq_nonneg (ℓ*x)]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*r)] at hb
  apply le_of_mul_le_mul_left _ hℓ
  change ℓ * |E| ≤ _
  refine ((mul_le_mul_of_nonneg_right (by linarith only [hlo,hl] : ℓ ≤ 2*r)
    (abs_nonneg E)).trans hb).trans_eq ?_
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.expand141
