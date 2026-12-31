module
public import Budget108
public import Gap108

@[expose] public section

/-! The coefficient remaining after the entropy lower bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

namespace Scale
variable {ℓ r : ℝ} (H : Scale d q ℓ r)
include H

theorem err : errS q r ≤ 10000 * ℓ^2 * tol q := by
  obtain ⟨ht,h1,h2,_⟩ := H.tol_bounds
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hr : 0 < r := by linarith only [H.low]
  have he : errS q r = (q:ℝ)*exp (-r)*(tol q + (1+tol q)*108*r*tol q) +
      3416*tol q + 2000*(1/√q) := by
    have htq : √q/(q:ℝ) = 1/√q := by
      rw [div_eq_div_iff hp.ne' (by positivity),←sq,sq_sqrt hp.le,one_mul]
    rw [← htq]
    unfold errS devPrice resS tol
    field_simp
    ring
  rw [he]
  have ha : tol q + (1+tol q)*108*r*tol q ≤ 217*ℓ*tol q := by
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ r * tol q by positivity),
      mul_le_mul_of_nonneg_right H.high ht.le,mul_le_mul_of_nonneg_right H.lp ht.le]
  have hb := mul_le_mul H.upper ha (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_right (show 1 ≤ ℓ^2 by nlinarith only [H.lp]) ht.le
  linarith only [hb,h2,hc,ht]

theorem tangent : (d:ℝ)*q/(2*((q:ℝ)-1)^2) ≤ r/2 + 2*r*(1/(q:ℝ)) := by
  have hp := H.qp
  have hm : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hr : 0 < r := by linarith only [H.low]
  have hh : (q:ℝ)^3 ≤ q*((q:ℝ)-1)^2 + 4*((q:ℝ)-1)^2 := by
    nlinarith only [H.many]
  rw [H.eqn]
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_left hh hr.le]

theorem fine (hs : 0 ≤ Draw84.rate d q) :
    (d:ℝ)*q/(2*((q:ℝ)-1)^2) + (q:ℝ)*exp (-r) - (log q - 2/√q) + errS q r ≤
      (10^7 * ℓ^2 * (q:ℝ)^(-(1/8):ℝ))/100 := by
  obtain ⟨ht,_,h2,h3⟩ := H.tol_bounds
  have hp := H.qp
  have hr : 0 < r := by linarith only [H.low]
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have he : exp (-r) ≤ 4*ℓ*tol q := by
    have hu := mul_le_mul_of_nonneg_right H.upper (show 0 ≤ 1/(q:ℝ) by positivity)
    rw [←mul_div_assoc,mul_one,mul_div_cancel_left₀ _ hp.ne'] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hm := rate_m_gap (by linarith only [H.many]) H.low H.eqn hs
  have hh := mul_le_mul H.high he (exp_pos _).le hℓ.le
  have hc := mul_le_mul H.high h3 (by positivity) hℓ.le
  change _ ≤ (10^7 * ℓ^2 * tol q)/100
  rw [show (2:ℝ)/√q = 2*(1/√q) by ring]
  linarith only [H.err,H.tangent,hm,hh,h2,hc,ht,
    mul_le_mul_of_nonneg_right H.lp ht.le,
    mul_le_mul_of_nonneg_right H.lp (show 0 ≤ ℓ*tol q by positivity)]

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.err
#print axioms PaperB.Overlap107.Scale.tangent
#print axioms PaperB.Overlap107.Scale.fine

