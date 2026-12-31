module
public import Event96

@[expose] public section

namespace PaperB.Redraw93
open Real ScaleR50

/-- The finite-size correction to the exponent costs at most 1/200.
Bounding the correction separately keeps the cost independent of d. -/
private theorem rate97 {n d : ℝ} (hd : 1 ≤ d) (hn : d^2+d ≤ n) :
    d/n < 1 ∧ (rate (d/n)-d/n)*(n/200) ≤ 1/200 ∧ rate (d/n)*(n/200) ≤ d/100 := by
  have hd₀ := zero_lt_one.trans_le hd
  have hdn : d < n := by linarith only [hn, sq_pos_of_pos hd₀]
  have hn₀ := hd₀.trans hdn
  have ht := (div_lt_one hn₀).mpr hdn
  have h₁ : rate (d/n)*n ≤ d+1 := by
    rw [rate, div_mul_eq_mul_div, div_mul_cancel₀ d hn₀.ne', div_le_iff₀ (sub_pos.mpr ht)]
    field_simp
    linarith only [hn]
  have h₂ := div_mul_cancel₀ d hn₀.ne'
  exact ⟨ht, by linarith only [h₁,h₂], by linarith only [h₁,hd]⟩

/-- Numerical exposure budget at frozen fraction 1/200. -/
theorem budget97 {n p k : ℕ} {d ℓ A M : ℝ}
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hn : d^6*ℓ ≤ n)
    (hp : 0 < p) (hlo : ℓ/2 ≤ d/p) (hup : d/p ≤ 2*ℓ)
    (hk : 2 ≤ k) (hA : 0 ≤ A) (hA' : A ≤ ℓ/32)
    (hM : 3 + (d/p)/((k:ℝ)-1) ≤ M) :
    let R := d/p+M+A/70
    let r := (n:ℝ)/200
    let t := d/n
    let u := rate t
    t < 1 ∧ 2*A+2 < R ∧
      (k:ℝ)/(k-1)*(d+p/10)+(u-t)*r+A/(R-2*A-2)*(u*r) ≤ R*p := by
  intro R r t u
  have hl₁ : 2 ≤ ℓ := by linarith only [hl]
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hld : ℓ ≤ d := by rw [hd]; linarith only [add_one_le_exp ℓ]
  have hd₁ : 1 ≤ d := by linarith only [hl₁,hld]
  have hd₀ := zero_lt_one.trans_le hd₁
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ)-1 := by linarith only [hk₂]
  have hsize : d^2+d ≤ (n:ℝ) := by
    have h₂ := mul_le_mul_of_nonneg_left hl₁ (show 0 ≤ d^6 by positivity)
    linarith only [hn,h₂,pow_le_pow_right₀ hd₁ (by decide : 2 ≤ 6),
      le_self_pow₀ hd₁ (by decide : 2 ≠ 0)]
  obtain ⟨ht,hfinite,hur⟩ := rate97 hd₁ hsize
  have hp₁ : 1 ≤ 2*(p:ℝ) := by
    apply le_of_mul_le_mul_left _ hl₀
    linarith only [hld,(div_le_iff₀ hp₀).mp hup]
  have hm : 3 ≤ M := by
    exact (le_add_of_nonneg_right (by positivity)).trans hM
  have hgap : 4/5*(d/p) ≤ R-2*A-2 := by
    unfold R
    linarith only [hm,hlo,hA,hA']
  have hpos := lt_of_lt_of_le (by positivity : 0 < 4/5*(d/p)) hgap
  refine ⟨ht, by linarith only [hpos], ?_⟩
  have hcharge : A/(R-2*A-2)*(u*r) ≤ A/70*p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have h₁ : A*(u*r) ≤ A*(d/100) := mul_le_mul_of_nonneg_left hur hA
    have h₂ := mul_le_mul_of_nonneg_left hgap (show 0 ≤ A/70*p by positivity)
    have h₃ : A/70*p * (4/5*(d/p)) = 2*A*d/175 := by field_simp; ring
    linarith only [h₁,h₂,h₃,mul_nonneg hA hd₀.le]
  have hmain : (k:ℝ)/(k-1)*(d+p/10) ≤ d+(M-3)*p+p/5 := by
    have h₁ : d/((k:ℝ)-1) ≤ (M-3)*p := by
      rw [← div_le_iff₀ hp₀, div_right_comm]
      linarith only [hM]
    have h₂ : (k:ℝ)/(k-1) ≤ 2 := (div_le_iff₀ hk₀).mpr (by linarith only [hk₂])
    have h₃ : (k:ℝ)/(k-1)*d = d + d/((k:ℝ)-1) := by field_simp; ring
    rw [mul_add, h₃]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp₀.le]
  have he : R*p = d+M*p+A/70*p := by
    unfold R
    rw [add_mul,add_mul,div_mul_cancel₀ _ hp₀.ne']
  have hfix : (u-t)*r ≤ 1/200 := hfinite
  linarith only [hmain,hcharge,he,hfix,hp₁]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.budget97
