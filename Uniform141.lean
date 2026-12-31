module
public import Expand141
public import Error141
public import Precision141

@[expose] public section

/-! A uniform estimate on the shrinking transition band, including
the rounding error at the central integer palette. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1800000
variable {d q : ℕ} {ℓ r x : ℝ}

theorem Scale.lead141 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ))
    (hr : r = ℓ - 2*log ℓ + log 2 + x) :
    log (q:ℝ) - r/2 - (q:ℝ)*exp (-r) =
      ℓ - log r - r/2 - ℓ^2/(2*r)*exp (-x) := by
  have hp : 0 < r := by linarith only [H.low]
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hd : exp ℓ = r*(q:ℝ) := by rw [he,H.eqn,exp_log (by positivity)]
  have hlog : log (q:ℝ) = ℓ - log r := by rw [he,H.eqn,log_mul hp.ne' hq.ne']; ring
  have hm : exp ℓ * exp (-r) * 2 = ℓ^2 * exp (-x) := by
    rw [←exp_add,show ℓ + -r = 2*log ℓ + -x - log 2 by linarith only [hr],
      exp_sub,exp_log (by norm_num : (0:ℝ) < 2),exp_add,two_mul,exp_add,exp_log hl]
    ring
  rw [hd] at hm
  rw [hlog]
  congr 1
  field_simp
  linarith only [hm]

theorem narrow141 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hr : (d:ℝ)/q = log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 + x)
    (hx : |x| ≤ 3*(log (log (d:ℝ))/log d)) :
    |Draw84.rate d q - (log (d:ℝ)*x/2 - log (log (d:ℝ)))| ≤
      1100*((log (log (d:ℝ)))^2/log d) := by
  have hp : 0 < log (d:ℝ) := by linarith only [hl]
  have hj : 1 ≤ log (log (d:ℝ)) :=
    (le_log_iff_exp_le hp).mpr (by linarith only [hl,exp_one_lt_d9])
  have hx' : |x| ≤ 1/10 := by
    refine hx.trans ?_
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [log_small141 hl,hl]
  have hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10 := by
    rwa [hr,add_sub_cancel_left]
  have H := scale_of_band (band135 hq hl hb).1 hl rfl rfl hb
  have h₁ := H.error141.trans (precision141 hl)
  rw [H.lead141 rfl hr] at h₁
  have h₂ := expand141 hl hr hx'
  have h₃ : log (d:ℝ)*x^2 ≤ 9*((log (log (d:ℝ)))^2/log d) := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at ht
    exact (mul_le_mul_of_nonneg_left ht hp.le).trans_eq (by field_simp; ring)
  have h₄ : 1/log (d:ℝ) ≤ (log (log (d:ℝ)))^2/log d :=
    div_le_div_of_nonneg_right (one_le_pow₀ hj) hp.le
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans
    (by linarith only [h₃,h₄,show 0 ≤ 1/log (d:ℝ) by positivity]))

theorem centered141 (hl : 10^36 ≤ log (d:ℝ)) :
    let ℓ := log (d:ℝ)
    let L := ℓ - 2*log ℓ + log 2
    |Draw84.rate d ⌈(d:ℝ)/L⌉₊ + log ℓ| ≤ 1200*((log ℓ)^2/ℓ) := by
  intro ℓ L
  let q := ⌈(d:ℝ)/L⌉₊
  let x := (d:ℝ)/q - L
  have hp : 0 < ℓ := by unfold ℓ; linarith only [hl]
  have hj : 1 ≤ log ℓ :=
    (le_log_iff_exp_le hp).mpr (by unfold ℓ; linarith only [hl,exp_one_lt_d9])
  obtain ⟨hq,hlo,hhi⟩ := ceiling140 (u:=L) hl (by unfold L ℓ; rw [sub_self,abs_zero]; norm_num)
  have hh : |x| ≤ ℓ^2/d := by
    rw [abs_of_nonpos hhi]
    exact neg_le.mp hlo
  have hd : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hl
    norm_num at hl
  have hs : |x| ≤ 1/ℓ^2 := by
    refine hh.trans ?_
    rw [div_le_div_iff₀ hd (by positivity)]
    have h := MarginU50.power hl (by decide : 4 ≤ 100)
    rw [exp_log hd] at h
    unfold ℓ
    linarith only [h,hd]
  have hx : |x| ≤ 3*(log ℓ/ℓ) := by
    refine hs.trans ?_
    field_simp
    have h : 1 ≤ ℓ := by unfold ℓ; linarith only [hl]
    linarith only [one_le_mul_of_one_le_of_one_le h hj]
  have ht := narrow141 (d:=d) (q:=q) (x:=x) hq hl (by unfold x L ℓ; ring) hx
  have he : |ℓ*x/2| ≤ (log ℓ)^2/ℓ := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hp.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    field_simp
    linarith only [one_le_pow₀ hj (n:=2)]
  change |Draw84.rate d q + log ℓ| ≤ _
  rw [show Draw84.rate d q + log ℓ = Draw84.rate d q - (ℓ*x/2 - log ℓ) + ℓ*x/2 by ring]
  refine (abs_add_le _ _).trans ((add_le_add ht he).trans ?_)
  unfold ℓ
  linarith only [he,abs_nonneg (log (d:ℝ)*x/2)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.lead141
#print axioms PaperB.Overlap107.narrow141
#print axioms PaperB.Overlap107.centered141
