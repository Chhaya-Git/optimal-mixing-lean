module
public import Compare99

@[expose] public section

namespace PaperB.Clear97
open Real Penalty87 Draw84
variable {n d q Q : ℕ} {ℓ : ℝ}

private theorem logs99 (H : ScopeH50.Data n d ℓ) :
    20 ≤ log ℓ ∧ 10^9*log ℓ ≤ ℓ := by
  constructor
  · rw [le_log_iff_exp_le H.hℓ]
    have hh := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 20
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith only [hh,H.min]
  · have hl := H.hℓ
    have hh := log_le_sub_one_of_pos (show 0 < ℓ/10^10 by positivity)
    rw [log_div hl.ne' (by norm_num)] at hh
    norm_num at hh
    linarith only [H.min,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000000000)]

private theorem error_mean99 (H : ScopeH50.Data n d ℓ)
    (hb : |(d:ℝ)/((Q:ℝ)+1) - (ℓ-2*log ℓ+log 2)| ≤ 1/10) :
    2 ≤ Q ∧ Q ≤ d ∧ (d:ℝ)/Q ≤ ℓ ∧ scaleD d Q/Q ≤ 1/10^10 := by
  have hℓ : 220 ≤ ℓ := by linarith only [H.hl]
  obtain ⟨h32,hqd,hsize,_,_,hhi⟩ := band_ratios (Nat.cast_nonneg Q)
    hℓ (logs99 H).1 (huge_degree H.log hℓ) hb
  have hQ : 2 ≤ Q := by exact_mod_cast (show 2 ≤ (Q:ℝ) by linarith only [h32])
  have hQ₀ : 0 < (Q:ℝ) := by linarith only [h32]
  have hd : Q+1 ≤ d := by exact_mod_cast hqd
  have hD := (band_scale H.hd (by linarith only [h32] : 2 ≤ (Q:ℝ)) H.hℓ H.log
    hsize hqd hb (scale_sandwich hQ hd)).2
  have hg := MarginU50.power H.min (by decide : 4 ≤ 100)
  rw [H.log] at hg
  have hx : 10^10*ℓ^2 ≤ (Q:ℝ) := by
    apply le_of_mul_le_mul_left _ H.hℓ
    linarith only [hg,(div_le_iff₀ hQ₀).mp hhi,
      mul_le_mul_of_nonneg_right H.min (pow_pos H.hℓ 3).le, pow_pos H.hℓ 3]
  refine ⟨hQ,by omega,hhi,?_⟩
  rw [div_le_div_iff₀ hQ₀ (by norm_num)]
  linarith only [hD,hx]

private theorem missing_mean99 (hd : Q ≤ d) (hQ : 2 ≤ Q)
    (ht : scaleD d Q/Q ≤ 1/10^10) (h : (Q:ℝ)+1 = q) :
    -log (p d Q) ≤ (q:ℝ)*exp (-((d:ℝ)/q))*(1+1/10^9) := by
  have hQ₁ : (1:ℝ) < Q := by exact_mod_cast hQ
  have hQ₀ := zero_lt_one.trans hQ₁
  have hq : (Q:ℝ) ≤ q := by linarith only [h]
  have hx : 0 < 1-1/(Q:ℝ) := sub_pos.mpr ((div_lt_one hQ₀).mpr hQ₁)
  have he : (1-1/(Q:ℝ))^d ≤ exp (-((d:ℝ)/q)) := by
    rw [← log_le_log_iff (pow_pos hx _) (exp_pos _),log_pow,log_exp]
    have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) (Nat.cast_nonneg (α:=ℝ) d)
    have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d) hQ₀ hq
    rw [← mul_one_div (d:ℝ) (Q:ℝ)] at h₂
    linarith only [h₁,h₂]
  have hu := (finite_log hQ hd
    (show scaleD d Q/Q ≤ 1/20 by linarith only [ht]) 0 (Nat.zero_le _)).2
  simp only [cover_empty, log_one, zero_sub, Nat.cast_zero, sub_zero] at hu
  rw [← mul_assoc] at hu
  refine hu.trans ?_
  exact mul_le_mul (mul_le_mul hq he (pow_pos hx _).le (by positivity))
    (show 1+10*(scaleD d Q/Q) ≤ 1+1/10^9 by linarith only [ht])
    (by positivity) (by positivity)

/-- The sign test controls the mean almost at the half-logarithm scale,
including the small part of the band above the previous comparison range. -/
theorem mean99 (H : ScopeH50.Data n d ℓ) (hq : Penalty87.eligible d ℓ q) :
    (1-1/10^7)*ℓ/2 ≤ (q:ℝ)*Real.exp (-((d:ℝ)/q)) := by
  obtain ⟨hq,hb,hr⟩ := hq
  let Q := q-1
  have hQq : (Q:ℝ)+1 = q := by
    exact_mod_cast (show Q+1=q by unfold Q; omega)
  rw [← hQq] at hb
  obtain ⟨hQ,hd,hhi,ht⟩ := error_mean99 H hb
  have hmiss := missing_mean99 hd hQ ht hQq
  have hQ₀ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq₁ : (1:ℝ) < q := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans hq₁
  have hx : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one hq₀).mpr hq₁)
  have hw := log_le_sub_one_of_pos (inv_pos.mpr hx)
  have heq : (1-1/(q:ℝ))⁻¹-1 = 1/(Q:ℝ) := by
    rw [show (Q:ℝ) = (q:ℝ)-1 by linarith only [hQq]]
    have hne := sub_pos.mpr hq₁
    field_simp
    ring
  rw [log_inv,heq] at hw
  have hfall : -((d:ℝ)*log (1-1/(q:ℝ))) ≤ ℓ := by
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
    rwa [mul_one_div]
  have hlog : ℓ ≤ log ℓ + log (q:ℝ) := by
    rw [← log_mul H.hℓ.ne' hq₀.ne',le_log_iff_exp_le (mul_pos H.hℓ hq₀),H.log]
    exact ((div_le_iff₀ hQ₀).mp hhi).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hQq]) H.hℓ.le)
  unfold Draw84.rate at hr
  change log (q:ℝ) + (d:ℝ)/2*log (1-1/(q:ℝ)) + log (p d Q) ≤ -1/(q:ℝ) at hr
  have hneg : -1/(q:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hq₀.le
  norm_num at hmiss ⊢
  linarith only [hmiss,hr,hneg,hfall,hlog,(logs99 H).2,H.hℓ]

end PaperB.Clear97
#print axioms PaperB.Clear97.mean99
