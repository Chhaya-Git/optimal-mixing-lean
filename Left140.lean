module
public import Common139
public import Bound86

@[expose] public section

/-! A positive isolation rate on the denser side of the transition band.
The finite coupon inequality suffices, with no asymptotic remainder. -/
noncomputable section
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1500000

theorem left_mass140 {q r ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (he : exp ℓ = r*q) (hr : 997/1000*ℓ ≤ r)
    (hx : 9/100 ≤ r - (ℓ - 2*log ℓ + log 2)) :
    q * exp (-r) ≤ 47/100 * ℓ := by
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hr' : 0 < r := by linarith only [hr,hℓ]
  let u := ℓ - r + log 2 - 2*log ℓ
  have hu : 109/100 ≤ exp (-u) := by
    apply le_trans _ (add_one_le_exp (-u))
    unfold u
    linarith only [hx]
  have hv := mul_le_mul_of_nonneg_right hu (exp_pos u).le
  rw [←exp_add,neg_add_cancel,exp_zero] at hv
  have heq : ℓ^2 * exp u = 2 * r * (q*exp (-r)) := by
    have h : exp (2*log ℓ) = ℓ^2 := by rw [two_mul,exp_add,exp_log hℓ,sq]
    rw [←h,←exp_add,show 2*log ℓ + u = ℓ + -r + log 2 by unfold u; ring,
      exp_add,exp_log (by norm_num : (0:ℝ) < 2),exp_add,he]
    ring
  apply le_of_mul_le_mul_left _ hr'
  linarith only [heq,mul_le_mul_of_nonneg_left hv (sq_nonneg ℓ),
    mul_le_mul_of_nonneg_right hr hℓ.le,sq_nonneg ℓ]

private theorem small140 {r : ℝ} (hr : 8000 ≤ r) :
    2*r*exp (-r) ≤ 1/1000 := by
  have hp : 0 < r := by linarith
  have h : (r/2)^2 ≤ exp r := by
    have h₁ : r/2 ≤ exp (r/2) := by linarith only [add_one_le_exp (r/2)]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [sq (exp _),←exp_add,add_halves] at h₂
    exact h₂
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [h,mul_le_mul_of_nonneg_right hr hp.le]

theorem left_coupon140 {d Q : ℕ} {r : ℝ} (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (he : (d:ℝ) = r*((Q:ℝ)+1)) (hr : 8000 ≤ r) :
    -((Q:ℝ)*exp (-r)*(101/100)) ≤ log (p d Q) := by
  have hQ₂ : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : 0 < (Q:ℝ) := by linarith
  have h₁ : 0 < 1-1/(Q:ℝ) := sub_pos.mpr ((div_lt_one hQ₀).mpr (by linarith))
  have h₂ : 1-1/(Q:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hD : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hpow : (1-1/(Q:ℝ))^(d-1) ≤ exp (-r) := by
    apply (log_le_iff_le_exp (pow_pos h₁ _)).mp
    rw [log_pow,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₁) (sub_nonneg.mpr hD)).trans ?_
    rw [he,show 1-1/(Q:ℝ)-1 = -(1/(Q:ℝ)) by ring,mul_neg,neg_le_neg_iff,
      ←mul_div_assoc,le_div_iff₀ hQ₀]
    linarith only [hr]
  have hbase : (1-1/(Q:ℝ))^d ≤ exp (-r) :=
    (pow_le_pow_of_le_one h₁.le h₂ (Nat.sub_le d 1)).trans hpow
  have ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 1/1000 := by
    rw [mul_div_right_comm]
    have hratio : (d:ℝ)/Q ≤ 2*r := by
      rw [div_le_iff₀ hQ₀,he]
      linarith only [mul_le_mul_of_nonneg_left hQ₂ (show 0 ≤ r by linarith only [hr]),hr]
    exact (mul_le_mul hratio hpow (pow_nonneg h₁.le _) (by linarith only [hr])).trans
      (small140 hr)
  have h := (finite_log hQ hd (ht.trans (by norm_num)) 0 (Nat.zero_le _)).2
  simp only [Nat.cast_zero,sub_zero,cover_empty,log_one,zero_sub] at h
  have h' : (Q:ℝ) * ((1-1/(Q:ℝ))^d *
      (1+10*((d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q))) ≤ (Q:ℝ)*exp (-r)*(101/100) := by
    rw [mul_assoc (Q:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hbase (by linarith only [ht])
      (by have := h₁.le; positivity) (exp_pos _).le) hQ₀.le
  linarith only [h,h']

private theorem left_edge140 {q r ℓ : ℝ} (hq : 100 ≤ q) (hr : 0 < r) (hr' : r ≤ ℓ) :
    -(51/100)*ℓ ≤ r*q/2 * log (1-1/q) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hq₂ : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hq₀).mpr (by linarith))
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq₂)
  have hi : (1-1/q)⁻¹-1 = 1/(q-1) := by field_simp; ring
  rw [log_inv,hi] at h
  have hh : r*q/2 * (1/(q-1)) ≤ 51/100*r := by
    rw [←mul_div_assoc,div_le_iff₀ hq₁]
    linarith only [mul_le_mul_of_nonneg_left hq hr.le,hr]
  linarith only [hh,hr',mul_le_mul_of_nonneg_left h (show 0 ≤ r*q/2 by positivity)]

theorem left_margin140 {d q : ℕ} (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ)-2*log (log (d:ℝ))+log 2)| ≤ 1/10)
    (hx : 9/100 ≤ (d:ℝ)/q - (log (d:ℝ)-2*log (log (d:ℝ))+log 2)) :
    log (d:ℝ)/100 ≤ Draw84.rate d q := by
  let r := (d:ℝ)/q
  let ℓ := log (d:ℝ)
  obtain ⟨hq',hd⟩ := band135 hq hl hb
  have H : Scale d q ℓ r := scale_of_band hq' hl rfl rfl hb
  have hp := H.qp
  have hr : 0 < r := by linarith only [H.low]
  have he : exp ℓ = r*q := (exp_log (H.eqn.symm ▸ mul_pos hr hp)).trans H.eqn
  obtain ⟨h₁,h₂,h₃⟩ := band_rate108 hl hb
  have hlog : 999/1000 * ℓ ≤ log (q:ℝ) := by
    have hz : ℓ = log r + log q := by rw [← log_mul hr.ne' hp.ne',←H.eqn]
    linarith only [hz,h₃,log_le_log hr h₂]
  have hmass := left_mass140 hl he h₁ hx
  have hrate := left_edge140 (show (100:ℝ) ≤ q by linarith only [H.many]) hr h₂
  rw [← H.eqn] at hrate
  have hcoupon := left_coupon140 (d:=d) (Q:=q-1) (r:=r) (by omega) (by omega)
    (by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,sub_add_cancel,H.eqn])
    (by linarith only [hl,h₁])
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hcoupon
  unfold Draw84.rate
  linarith only [hlog,hrate,hcoupon,hmass,exp_pos (-r),hl]

theorem left140 {d q : ℕ} (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ)-2*log (log (d:ℝ))+log 2)| ≤ 1/10)
    (hx : 9/100 ≤ (d:ℝ)/q - (log (d:ℝ)-2*log (log (d:ℝ))+log 2)) :
    exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q :=
  (show exp (-(log (d:ℝ))^2/10) ≤ 1 from exp_le_one_iff.mpr
    (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))).trans
    ((show (1:ℝ) ≤ log d/100 by linarith only [hl]).trans (left_margin140 hq hl hb hx))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.left_mass140
#print axioms PaperB.Overlap107.left_coupon140
#print axioms PaperB.Overlap107.left_margin140
#print axioms PaperB.Overlap107.left140
