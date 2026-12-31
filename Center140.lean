module
public import Round140
public import Gap108

@[expose] public section

/-! A finite sign calculation at and above the proposed central palette. A squared difference suffices. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

theorem rate_upper140 {r : ℝ} (hq : (100:ℝ) ≤ q) (hr : 300 ≤ r) (hd : (d:ℝ) = r*q) :
    Draw84.rate d q ≤ log (q:ℝ) - r/2 - (q:ℝ)*exp (-r) + 3*r*exp (-r) := by
  have h₀ : 0 < (q:ℝ) := by linarith only [hq]
  have h₁ : 100 ≤ q := by exact_mod_cast hq
  have h₂ : q ≤ d := by
    exact_mod_cast (show (q:ℝ) ≤ d by rw [hd]; exact le_mul_of_one_le_left h₀.le (by linarith))
  have hc := log_p_upper (k:=q-1) (d:=d) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hc
  have h₃ : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one h₀).mpr (by linarith))
  have he : (d:ℝ)/2 * log (1-1/(q:ℝ)) ≤ -r/2 := by
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₃)
      (show 0 ≤ (d:ℝ)/2 by positivity)).trans_eq ?_
    rw [hd]
    field_simp
    ring
  unfold Draw84.rate
  linarith only [he,hc,missing_lower hq hr hd]

theorem center_mass140 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ))
    (hc : r ≤ ℓ - 2*log ℓ + log 2) :
    ℓ - r/2 ≤ (q:ℝ)*exp (-r) := by
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hr : 0 < r := by linarith only [H.low]
  have hd : exp ℓ = r*q := by
    have hp := H.qp
    rw [he, H.eqn,exp_log (by positivity)]
  have h : ℓ^2 ≤ 2*r*((q:ℝ)*exp (-r)) := by
    have hu := exp_le_exp.mpr (show 2*log ℓ ≤ ℓ + -r + log 2 by linarith only [hc])
    rw [two_mul,exp_add,exp_log hl,exp_add,exp_log (by norm_num : (0:ℝ) < 2),exp_add,hd] at hu
    linarith only [hu]
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,sq_nonneg (ℓ-r)]


theorem central140 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ))
    (hc : r ≤ ℓ - 2*log ℓ + log 2) :
    Draw84.rate d q ≤ 1 - log r ∧ Draw84.rate d q ≤ -1/(q:ℝ) := by
  have hr : 0 < r := by linarith only [H.low]
  have hq := H.qp
  have hu := rate_upper140 (by linarith only [H.many]) H.low H.eqn
  have hx := center_mass140 H he hc
  have hlog : log (q:ℝ) = ℓ - log r := by
    rw [he,H.eqn,log_mul hr.ne' hq.ne']
    ring
  have herr : 3*r*exp (-r) ≤ 1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [Penalty87.huge_linear (d:=exp r) rfl (by linarith only [H.low]),hr]
  have hh : Draw84.rate d q ≤ 1 - log r := by
    linarith only [hu,hx,hlog,herr]
  have h₂ : 2 ≤ log r := by
    rw [le_log_iff_exp_le hr,show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [H.low,exp_one_lt_d9,exp_pos 1]
  refine ⟨hh,hh.trans (le_trans (b:=(-1:ℝ)) (by linarith only [h₂]) ?_)⟩
  rw [le_div_iff₀ hq]
  linarith only [H.many]

theorem center_test140 (hl : 10^36 ≤ log (d:ℝ)) :
    let L := log (d:ℝ) - 2*log (log (d:ℝ)) + log 2
    let q := ⌈(d:ℝ)/L⌉₊
    2 ≤ q ∧ |(d:ℝ)/q - L| ≤ 1/10 ∧ Draw84.rate d q ≤ -1/(q:ℝ) := by
  intro L q
  obtain ⟨hq,h₁,h₂⟩ := center140 hl
  have hb : |(d:ℝ)/q - L| ≤ 1/10 := abs_le.mpr
    ⟨(by norm_num : -(1/10:ℝ) ≤ -(1/100)).trans h₁,h₂.trans (by norm_num)⟩
  have H := scale_of_band (band135 hq hl hb).1 hl rfl rfl hb
  exact ⟨hq,hb,(central140 H rfl (sub_nonpos.mp h₂)).2⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rate_upper140
#print axioms PaperB.Overlap107.center_mass140
#print axioms PaperB.Overlap107.central140
#print axioms PaperB.Overlap107.center_test140
