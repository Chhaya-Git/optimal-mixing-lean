module
public import Ball55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}


/-! On the exceptional samples use the coarse spectral bound.
Their energy charge is measured only on enlarged exceptional events. -/

lemma two {d t j : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hl : L ≤ 1/4) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hj : ∀ i, 0 ≤ j i) (hu : ∀ i, d i ≤ p + q*j i)
    (ht : ∀ i, 0 ≤ t i) :
    mean μ (fun i => d i / (1-2*L) * t i) ≤
      2*p * mean μ t + 2*q * mean μ (fun i => j i * t i) := by
  rw [← scalar,← scalar,← Star53.add]
  refine mono hμ fun i => ?_
  have h : d i / (1-2*L) ≤ 2*(p+q*j i) := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - 2*L)]
    linarith only [hu i,mul_le_mul_of_nonneg_left hl (add_nonneg hp (mul_nonneg hq (hj i)))]
  linarith only [mul_le_mul_of_nonneg_right h (ht i)]

theorem charge {d t j : Ω → ℝ} {p q E U h : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hl : 0 ≤ L) (hl' : L ≤ 1/4) (hh : 0 ≤ H)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hj : ∀ i, 0 ≤ j i) (hu : ∀ i, d i ≤ p + q*j i)
    (ht : ∀ i, 0 ≤ t i)
    (r : Rows Ω V L H (mean μ t) E h)
    (s : Rows Ω V L H (mean μ (fun i => j i * t i)) U h) :
    mean μ (fun i => d i / (1-2*L) * t i) ≤
      2050*p*E + 2050*q*U + 16*(p+q)*L*H*h := by
  have e := two hμ hl' hp hq hj hu ht
  linarith only [e,mul_le_mul_of_nonneg_left (mass_bound r hl hh) hp,
    mul_le_mul_of_nonneg_left (mass_bound s hl hh) hq]

#print axioms charge
end Rows55
