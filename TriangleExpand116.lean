module
public import TriangleScale116

@[expose] public section

/-! Control the quadratic and cubic terms and the finite-palette
correction separately. The leading correction in the q² scale is -1. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000

private theorem ratio116 {x : ℝ} (h : 100 ≤ x) :
    1 ≤ x^2/(x-1)^2 ∧ x^2/(x-1)^2 ≤ 1+8/x := by
  have hx : 0 < x := by linarith
  have hz : 0 < x-1 := by linarith
  constructor
  · rw [one_le_div (by positivity)]
    linarith
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_eq_mul_div,one_mul,
    ←sub_le_iff_le_add',le_div_iff₀ hx]
  nlinarith only [h,sq_nonneg (x-2)]

theorem triangle_expansion116 {x z ℓ : ℝ} (hx : 100 ≤ x)
    (hl : 1 ≤ ℓ) (hz : 0 ≤ z) (hu : z ≤ 1) (hm : x^2*z ≤ 5*ℓ) :
    |x^2*((1-1/(x-1)^2)*(1+z)^3-1) - (3*x^2*z-1)| ≤ 24*ℓ^3/x := by
  have hp : 0 < x := by linarith only [hx]
  have h₀ : 0 < ℓ := by linarith only [hl]
  have hs : z ≤ ℓ/x := by
    rw [le_div_iff₀ hp]
    have hh : 5*x ≤ x^2 := by nlinarith only [hx,sq_nonneg (x-5)]
    linarith only [hm,mul_le_mul_of_nonneg_right hh hz]
  have hl₂ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hl (by decide)
  have hl₃ : ℓ ≤ ℓ^3 := le_self_pow₀ hl (by decide)
  have hquad : 0 ≤ x^2*(3+z)*z^2 ∧ x^2*(3+z)*z^2 ≤ 24*ℓ^3/x := by
    refine ⟨by positivity,?_⟩
    rw [show x^2*(3+z)*z^2 = x^2*z*(3+z)*z by ring]
    refine (mul_le_mul (mul_le_mul hm (show 3+z ≤ 4 by linarith)
      (by positivity) (by positivity)) hs hz (by positivity)).trans ?_
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hl₂,sq_nonneg ℓ]) hp.le
  obtain ⟨ha,hb⟩ := ratio116 hx
  have ha' : x^2/(x-1)^2 ≤ 2 := hb.trans (by
    have he : 8/x ≤ 1 := (div_le_one hp).mpr (by linarith)
    linarith only [he])
  have he : 0 ≤ (1+z)^3-1 ∧ (1+z)^3-1 ≤ 7*z := by
    have h₁ : z^2 ≤ z := pow_le_of_le_one hz hu (by decide : (2:ℕ) ≠ 0)
    have h₂ : z^3 ≤ z := pow_le_of_le_one hz hu (by decide : (3:ℕ) ≠ 0)
    constructor
    · exact sub_nonneg.mpr (one_le_pow₀ (by linarith))
    linarith only [h₁,h₂]
  have hc : 1 ≤ x^2/(x-1)^2*(1+z)^3 :=
    one_le_mul_of_one_le_of_one_le ha (by linarith only [he.1])
  have hd : x^2/(x-1)^2*(1+z)^3 ≤ 1 + 24*ℓ^3/x := by
    have hv : 8/x+14*(ℓ/x) ≤ 24*ℓ^3/x := by
      rw [←mul_div_assoc,←add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hl,hl₃]) hp.le
    linarith only [hv,hb,hs,mul_le_mul ha' he.2 he.1 (by norm_num)]
  rw [show x^2*((1-1/(x-1)^2)*(1+z)^3-1) - (3*x^2*z-1) =
    x^2*(3+z)*z^2 - (x^2/(x-1)^2*(1+z)^3 - 1) by ring]
  exact abs_le.mpr ⟨by linarith only [hd,hquad.1],by linarith only [hc,hquad.2]⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.triangle_expansion116
