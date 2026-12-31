module
public import Weighted108
public import Band108

@[expose] public section

/-! A deliberately weaker covering estimate suffices. The displayed
coefficients absorb the constants and logarithms in (keep) for large q. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def tol (q : ℕ) := (q:ℝ)^(-(1/8):ℝ)

def CoverInput (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  Keep x P (1/√q) (tol q) (tol q/q) (costs x P (tol q) (√q))

structure Scale (d q : ℕ) (ℓ r : ℝ) : Prop where
  big : 10^36 ≤ ℓ
  many : (100:ℝ)^8 ≤ q
  low : 300 ≤ r
  eqn : (d:ℝ) = r*q
  high : r ≤ ℓ
  loglo : ℓ/2 ≤ log (q:ℝ)
  loghi : log (q:ℝ) ≤ ℓ
  lower : ℓ ≤ 25*((q:ℝ)*exp (-r))
  upper : (q:ℝ)*exp (-r) ≤ 4*ℓ

namespace Scale
variable {ℓ r : ℝ} (H : Scale d q ℓ r)
include H

theorem qp : 0 < (q:ℝ) := by linarith only [H.many]
theorem lp : 1 ≤ ℓ := by linarith only [H.big]
theorem dp : 300*(q:ℝ) ≤ d := by rw [H.eqn]; exact mul_le_mul_of_nonneg_right H.low H.qp.le

theorem tol_bounds : 0 < tol q ∧ tol q ≤ 1 ∧ 1/√q ≤ tol q ∧ 1/(q:ℝ) ≤ tol q := by
  have hq : 1 ≤ (q:ℝ) := by linarith only [H.many]
  have hp := H.qp
  have hs : 1/√q ≤ tol q := by
    rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hx : √q ≤ (q:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le,by nlinarith only [hq]⟩
  unfold tol
  exact ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num),hs,
    (one_div_le_one_div_of_le (by positivity) hx).trans hs⟩

end Scale

theorem scale_of_band {ℓ r : ℝ} (hq : 3 ≤ q) (hl : 10^36 ≤ ℓ)
    (he : ℓ = log (d:ℝ)) (hr : r = (d:ℝ)/q)
    (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10) : Scale d q ℓ r := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := band108 hq hl he hr hb
  exact ⟨hl,h1,h2,h3,h4,h5,h6,h7,h8⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.tol_bounds
#print axioms PaperB.Overlap107.scale_of_band

