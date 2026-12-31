module
public import Size45
public import Cutoff45

@[expose] public section

noncomputable section
namespace High105
open Real
set_option maxHeartbeats 1300000
variable {ℓ b q a c t : ℝ}

/-- Both scalar hypotheses of Root44.short_root for the direct redraw.
The full loss from unavailable colours is at most q/(10ℓ). -/
theorem budget (hl : 10^36 ≤ ℓ) (hb : 10000*ℓ ≤ b) (hq : 0 < q)
    (hr : exp ℓ/q ≤ ℓ) (hM : 100*b ≤ q * exp (-(exp ℓ/q)))
    (ha : 0 ≤ a) (ha' : a ≤ exp ℓ) (hc : q-ℓ^2 ≤ c) (ht : t ≤ 4) :
    let k := (↑(2*Size45.D ℓ : ℕ):ℝ)
    let r := exp ℓ / q + 1
    a + 2*(k + a/(Cutoff45.lim b:ℝ)) ≤ (c-t-k)*r ∧
      49/100*b ≤ (c-t-k)*exp (-r) := by
  let k := (↑(2*Size45.D ℓ : ℕ):ℝ)
  let r := exp ℓ / q + 1
  let U := ℓ^2 + 4 + 5*k
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hkn : 0 ≤ k := Nat.cast_nonneg _
  have hU : 0 ≤ U := by unfold U; positivity
  have h₁ : U ≤ 10 * exp ℓ / ℓ^3 := by
    have hk : k = 2*(Size45.D ℓ : ℝ) := by unfold k; push_cast; rfl
    unfold U
    rw [hk]
    linarith only [Size45.cost hl, Size45.upper hl, show 0 ≤ exp ℓ/ℓ^3 by positivity]
  have h₂ : U*ℓ ≤ q/10 := by
    apply le_trans (mul_le_mul_of_nonneg_right h₁ hℓ.le)
    field_simp
    linarith only [(div_le_iff₀ hq).mp hr, mul_le_mul_of_nonneg_right
      (show 100 ≤ ℓ by linarith only [hl]) (show 0 ≤ ℓ*q by positivity)]
  have h₃ : U ≤ q/10 :=
    (le_mul_of_one_le_right hU (by linarith only [hl] : 1 ≤ ℓ)).trans h₂
  have hk : k ≤ U := by unfold U; linarith only [sq_nonneg ℓ,hkn]
  have h₄ : q-U ≤ c-t-k := by unfold U; linarith only [hc,ht,hkn]
  have h₅ : 100*ℓ ≤ (Cutoff45.lim b:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil (1/100*b))
    linarith only [hb]
  have h₆ : a/(Cutoff45.lim b:ℝ) ≤ q/100 := by
    refine (div_le_div_of_nonneg_left ha (by positivity) h₅).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [ha', (div_le_iff₀ hq).mp hr]
  constructor
  · have h₇ : U*r ≤ q/5 := by
      unfold r
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hr hU]
    have h₈ : q*r = exp ℓ+q := by
      rw [show r = exp ℓ/q+1 from rfl,mul_add,mul_div_cancel₀ _ hq.ne',mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₄ (show 0 ≤ r by unfold r; positivity))
    linarith only [ha',hk,h₃,h₆,h₇,h₈,hq]
  · have h₇ : q/2 ≤ c-t-k := by linarith only [h₃,h₄,hq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₇ (exp_pos _).le)
    rw [show -r = -(exp ℓ/q) + -1 by unfold r; ring, exp_add, exp_neg 1,
      ← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
    have hp : 0 ≤ b := by linarith only [hℓ,hb]
    linarith only [mul_le_mul_of_nonneg_left exp_one_lt_d9.le hp,hM,hp]

end High105
#print axioms High105.budget
