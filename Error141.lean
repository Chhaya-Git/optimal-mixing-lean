module
public import Left140
public import Center140

@[expose] public section

/-! A uniform finite error bound for the isolation exponent. In the
coupon term we keep the correction proportional to the miss probability. -/
noncomputable section
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1500000

private theorem small141 {r : ℝ} (hr : 300 ≤ r) :
    2*r*exp (-r) ≤ 1/20 := by
  have hp : 0 < r := by linarith
  have h : (r/2)^2 ≤ exp r := by
    have h₁ : r/2 ≤ exp (r/2) := by linarith only [add_one_le_exp (r/2)]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [sq (exp _),←exp_add,add_halves] at h₂
    exact h₂
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [h,hp,mul_le_mul_of_nonneg_right hr hp.le]

theorem coupon141 {d Q : ℕ} {r : ℝ} (hQ : 2 ≤ Q) (hd : Q+1 ≤ d)
    (he : (d:ℝ) = r*((Q:ℝ)+1)) (hr : 300 ≤ r) :
    -((Q:ℝ)*exp (-r)*(1+20*r*exp (-r))) ≤ log (p d Q) := by
  have hQ₂ : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : 0 < (Q:ℝ) := by linarith
  have h₁ : 0 < 1-1/(Q:ℝ) := sub_pos.mpr ((div_lt_one hQ₀).mpr (by linarith))
  have h₂ : 1-1/(Q:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (1-1/(Q:ℝ))^(d-1) ≤ exp (-r) := by
    apply le_of_mul_le_mul_left _ hD
    refine (Penalty87.scale_sandwich hQ hd).2.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ?_) hD.le)
    rw [div_le_iff₀ hQ₀,he]
    linarith only [hr]
  have hbase : (1-1/(Q:ℝ))^d ≤ exp (-r) :=
    (pow_le_pow_of_le_one h₁.le h₂ (Nat.sub_le d 1)).trans hpow
  have ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 2*r*exp (-r) := by
    rw [mul_div_right_comm]
    have hratio : (d:ℝ)/Q ≤ 2*r := by
      rw [div_le_iff₀ hQ₀,he]
      linarith only [mul_le_mul_of_nonneg_left hQ₂ (show 0 ≤ r by linarith only [hr]),hr]
    exact mul_le_mul hratio hpow (pow_nonneg h₁.le _) (by linarith only [hr])
  have h := (finite_log hQ (show Q ≤ d by omega) (ht.trans (small141 hr)) 0 (Nat.zero_le _)).2
  simp only [Nat.cast_zero,sub_zero,cover_empty,log_one,zero_sub] at h
  have hh : (Q:ℝ) * ((1-1/(Q:ℝ))^d *
      (1+10*((d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q))) ≤ (Q:ℝ)*exp (-r)*(1+20*r*exp (-r)) := by
    rw [mul_assoc (Q:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hbase (by linarith only [ht])
      (by positivity) (exp_pos _).le) hQ₀.le
  linarith only [h,hh]

theorem edge141 {q r : ℝ} (hq : 2 ≤ q) (hr : 0 ≤ r) :
    -(r/2 + r/q) ≤ r*q/2 * log (1-1/q) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hq₂ : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hq₀).mpr (by linarith))
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq₂)
  have hi : (1-1/q)⁻¹-1 = 1/(q-1) := by field_simp; ring
  rw [log_inv,hi] at h
  have hh : r*q/2 * (1/(q-1)) ≤ r/2 + r/q := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hq hr]
  linarith only [hh,mul_le_mul_of_nonneg_left h (show 0 ≤ r*q/2 by positivity)]

variable {d q : ℕ} {ℓ r : ℝ}
theorem Scale.rate_lower141 (H : Scale d q ℓ r) :
    log (q:ℝ) - r/2 - (q:ℝ)*exp (-r) - (r/q + 20*(q:ℝ)*r*exp (-r)^2) ≤ rate d q := by
  have hr : 0 < r := by linarith only [H.low]
  obtain ⟨hq,hd⟩ := H.params134
  have h₁ := edge141 (show (2:ℝ) ≤ q by linarith only [H.many]) hr.le
  rw [←H.eqn] at h₁
  have h₂ := coupon141 (d:=d) (Q:=q-1) (r:=r) (by omega) (by omega)
    (by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,sub_add_cancel,H.eqn]) H.low
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at h₂
  unfold rate
  linarith only [h₁,h₂,exp_pos (-r),show 0 < r*exp (-r)^2 by positivity]

theorem Scale.error141 (H : Scale d q ℓ r) :
    |Draw84.rate d q - (log (q:ℝ) - r/2 - (q:ℝ)*exp (-r))| ≤ 1000*ℓ^4/d := by
  have hr : 0 < r := by linarith only [H.low]
  have hp := H.qp
  have hd : 0 < (d:ℝ) := H.eqn.symm ▸ mul_pos hr hp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hr₂ := pow_le_pow_left₀ hr.le H.high 2
  have hM₂ := pow_le_pow_left₀ (by positivity) H.upper 2
  have h₁ : r/q + 20*(q:ℝ)*r*exp (-r)^2 ≤ 1000*ℓ^4/d := by
    rw [le_div_iff₀ hd,H.eqn,
      show (r/q+20*(q:ℝ)*r*exp (-r)^2)*(r*q) =
        r^2 + 20*r^2*((q:ℝ)*exp (-r))^2 by field_simp]
    have hh := mul_le_mul hr₂ hM₂ (sq_nonneg _) (sq_nonneg _)
    linarith only [hh,hr₂,pow_le_pow_right₀ H.lp (by decide : 2 ≤ 4),pow_nonneg hℓ.le 4]
  have h₂ : 3*r*exp (-r) ≤ 1000*ℓ^4/d := by
    rw [le_div_iff₀ hd,H.eqn]
    have hh := mul_le_mul hr₂ H.upper (by positivity) (sq_nonneg _)
    linarith only [hh,pow_le_pow_right₀ H.lp (by decide : 3 ≤ 4),pow_nonneg hℓ.le 4]
  exact abs_le.mpr ⟨by linarith only [H.rate_lower141,h₁],
    by linarith only [rate_upper140 (by linarith only [H.many]) H.low H.eqn,h₂]⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.coupon141
#print axioms PaperB.Overlap107.edge141
#print axioms PaperB.Overlap107.Scale.rate_lower141
#print axioms PaperB.Overlap107.Scale.error141
