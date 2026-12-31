module
public import Budget100
public import Rate97

@[expose] public section

namespace PaperB.Redraw93
open Real

/-- The grid test with the five extra available colours retained in the target. -/
theorem rung100 {n p k : ℕ} {d ℓ D B M r y : ℝ}
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hn : d^6*ℓ ≤ n)
    (hp : 0 < p) (hlo : ℓ/2 ≤ d/p) (hup : d/p ≤ 2*ℓ)
    (hB : d/p ≤ ℓ-2*log ℓ+B) (hk : 2 ≤ k)
    (hM : 3+(d/p)/((k:ℝ)-1) ≤ M) (hD : 1 ≤ D)
    (hcost : exp (2*(B+(M+4)+10)) ≤ D) (hlog : log (32*D) ≤ ℓ/100)
    (hr : 0 ≤ r) (hr' : r ≤ (n:ℝ)/190)
    (hy : 1 ≤ y) (hy' : y ≤ ℓ) (hs : y*(D/ℓ) < 1) :
    ScheduleR50.rule n p k d r (1/y^10) (2/(y*(D/ℓ))+5) := by
  have h₀ : 0 < ℓ := by linarith only [hl]
  have hd₀ : 0 < d := by rw [hd]; exact exp_pos _
  have hy₀ := zero_lt_one.trans_le hy
  have hD₀ := zero_lt_one.trans_le hD
  have hden : 0 < y*(D/ℓ) := by positivity
  obtain ⟨hA,hA'⟩ := rate97_range hl hD hlog hy hy'
  obtain ⟨ht,hR,hbudget⟩ := budget100 hd hl hn hp hlo hup hk hA hA' hM hr hr'
  let A := log (32*D)+51*log y
  have hmin : 1/(2*ℓ^13) ≤ 2/y^10 := by
    have hpow : y^10 ≤ ℓ^13 := (pow_le_pow_left₀ hy₀.le hy' 10).trans
      (pow_le_pow_right₀ (hy.trans hy') (by decide : 10 ≤ 13))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hpow,pow_pos h₀ 13]
  have ha : 1/y^50 ≤ 2/y^10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_right₀ hy (by decide : 10 ≤ 50),pow_pos hy₀ 50]
  have hspec := rate97_spectral hd.symm hl hp hup hmin
  have hmargin := rate97_margin hd.symm hl hD hy ha
  have hhalf : 2/y^10/2 = 1/y^10 := by ring
  rw [hhalf] at hspec hmargin
  have htwo : 2/(y*(D/ℓ)) = 2*(1/(y*(D/ℓ))) := by ring
  refine ⟨A, d/p+M+A/70, ⟨hd₀.le,ht,hp,hk,hspec,hA,hR,by positivity,?_,hbudget⟩,?_⟩
  · have hw : 1 ≤ 1/(y*(D/ℓ)) := (le_div_iff₀ hden).mpr (by simpa using hs.le)
    calc
      4*(2/(y*(D/ℓ))+5) ≤ 5*(4*(2*(1/(y*(D/ℓ))))) := by linarith only [hw,htwo]
      _ ≤ exp 4 * (exp (-(d/p+(M+4)+A/70))*p) :=
        mul_le_mul (by linarith only [add_one_le_exp (4:ℝ)])
          (rate97_small hd.symm hl hp hup hB hD hcost hy) (by positivity) (exp_pos _).le
      _ = _ := by rw [← mul_assoc,← exp_add]; congr 2; ring
  · apply hmargin.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [htwo]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.rung100
