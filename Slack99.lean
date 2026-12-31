module
public import Slack44

@[expose] public section

/-! Generalisation of the pinned Slack44 calculation. A lower bound on
the mean number of available names replaces the off-band inequality.
The two relative losses of 10⁻⁷ fit within the old tolerance. -/
noncomputable section
open Real Slack44
namespace Slack99
set_option maxHeartbeats 2000000
variable {ℓ q r R v B A d : ℝ} {k : ℕ}

theorem slack (hB : B = 10 ^ 8 * exp 400) (hℓ : 10 ^ 12 * B ≤ ℓ) (hd : d = exp ℓ)
    (hr : r = d / q) (hr0 : 0 < r) (hthr : (1-1/10^7)*ℓ/2 ≤ q * exp (-r)) (hrℓ : r ≤ ℓ)
    (hv0 : 0 ≤ v) (hv4 : v ≤ 4) (hR : R = r * (1 + v / (2 * ℓ * (1 - 100 / ℓ))))
    (hk : (k : ℝ) ≤ 10 * d / ℓ ^ 3) (hA : A = B * exp (-R) * (1 + R)) :
    Steps44.z v - 1 / 10 ^ 5 ≤ Compose44.capLow q R (100 / ℓ) B 1 A k / ℓ := by
  have hℓ1 := ell_ge hB hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hB8 := B_ge hB
  have hB0 : 0 < B := by linarith
  have hd0 : 0 < d := hd ▸ exp_pos ℓ
  obtain ⟨hq, hq0⟩ := q_eq hd hr hr0
  obtain ⟨hRr0, hRr⟩ := R_sub_le hB hℓ hr0 hrℓ hv0 hv4 hR
  obtain ⟨_, hE, _⟩ := hB_auto hB hℓ hr0 hrℓ hv0 hv4 hR
  have hqe := hthr
  set X := q * exp (-R) with hX
  have hX0 : 0 ≤ X := by positivity
  set E := exp (2 * (100 / ℓ) * (1 + R))
  -- Pay for both small relative losses.
  have hz0 : 0 ≤ Steps44.z v := by unfold Steps44.z; positivity
  have hz1 : Steps44.z v ≤ 1 / 2 := by
    unfold Steps44.z
    have := exp_le_one_iff.mpr (show -v / 2 ≤ 0 by linarith); linarith
  have hsmall : 1 - 1 / 10 ^ 7 ≤ exp (-(1 / 10 ^ 7 : ℝ)) := by
    have := add_one_le_exp (-(1 / 10 ^ 7 : ℝ)); linarith
  have hexpR : exp (-r) * exp (-v / 2) * exp (-(1 / 10 ^ 7 : ℝ)) ≤ exp (-R) := by
    rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hXY : ℓ * Steps44.z v * (1 - 1 / 10 ^ 7)^2 ≤ X := by
    have h1 : (1-1/10^7)*ℓ / 2 * exp (-v / 2) ≤ q * exp (-r) * exp (-v / 2) :=
      mul_le_mul_of_nonneg_right hqe (exp_pos _).le
    have h2 : q * exp (-r) * exp (-v / 2) * (1 - 1 / 10 ^ 7) ≤
        q * exp (-r) * exp (-v / 2) * exp (-(1 / 10 ^ 7 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    have h3 : q * exp (-r) * exp (-v / 2) * exp (-(1 / 10 ^ 7 : ℝ)) ≤ X := by
      have := mul_le_mul_of_nonneg_left hexpR hq0.le
      rw [hX]; linarith [show q * exp (-r) * exp (-v / 2) * exp (-(1 / 10 ^ 7 : ℝ)) =
        q * (exp (-r) * exp (-v / 2) * exp (-(1 / 10 ^ 7 : ℝ))) by ring]
    have h4 : ℓ * Steps44.z v * (1 - 1 / 10 ^ 7)^2 = (1-1/10^7)*ℓ / 2 * exp (-v / 2) * (1 - 1 / 10 ^ 7) := by
      unfold Steps44.z; ring
    rw [h4]; nlinarith
  -- the `exp/B` factor
  have hEB : E / B ≤ 1 / 10 ^ 8 := by rw [div_le_iff₀ hB0]; linarith
  have hfac : X * (1 - 1 / 10 ^ 8) ≤ X * (1 - E / B) :=
    mul_le_mul_of_nonneg_left (by linarith) hX0
  -- `k A ≤ 10⁻⁷ X`
  have h1R : 1 + R ≤ ℓ + 4 := by linarith
  have h1R0 : 0 < 1 + R := by linarith
  have hkB : (k : ℝ) * B * (1 + R) ≤ 1 / 10 ^ 7 * q := by
    have s1 : (k : ℝ) * B * (1 + R) ≤ 10 * d / ℓ ^ 3 * B * (1 + R) := by gcongr
    have s2 : 10 * d / ℓ ^ 3 * B * (1 + R) = d / ℓ * (10 * B * (1 + R) / ℓ ^ 2) := by
      field_simp
    have s3 : 10 * B * (1 + R) / ℓ ^ 2 ≤ 1 / 10 ^ 7 := by
      rw [div_le_iff₀ (by positivity)]
      have hBl : B ≤ ℓ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
      have : B * (1 + R) ≤ ℓ / 10 ^ 12 * (ℓ + 4) := mul_le_mul hBl h1R h1R0.le (by positivity)
      nlinarith
    have s4 : d / ℓ ≤ q := by rw [hq]; exact div_le_div_of_nonneg_left hd0.le hr0 hrℓ
    calc (k : ℝ) * B * (1 + R) ≤ d / ℓ * (10 * B * (1 + R) / ℓ ^ 2) := s2 ▸ s1
      _ ≤ q * (1 / 10 ^ 7) := mul_le_mul s4 s3 (by positivity) hq0.le
      _ = _ := by ring
  have hkA : (k : ℝ) * A ≤ 1 / 10 ^ 7 * X := by
    have : (k : ℝ) * A = (k : ℝ) * B * (1 + R) * exp (-R) := by rw [hA]; ring
    rw [this, hX, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hkB (exp_pos _).le
  -- assemble
  rw [le_div_iff₀ hℓ0]
  unfold Compose44.capLow
  have hYl : ℓ * Steps44.z v ≤ ℓ / 2 := by nlinarith
  have hY0 : 0 ≤ ℓ * Steps44.z v := by positivity
  have hX2 : ℓ * Steps44.z v * (1 - 1 / 10 ^ 7)^2 * (1 - 11 / 10 ^ 8) ≤ X * (1 - 11 / 10 ^ 8) :=
    mul_le_mul_of_nonneg_right hXY (by norm_num)
  have hl : (Steps44.z v - 1 / 10 ^ 5) * ℓ = ℓ * Steps44.z v - ℓ / 10 ^ 5 := by ring
  show (Steps44.z v - 1 / 10 ^ 5) * ℓ ≤ X * (1 - E / B) - 1 - k * A
  rw [hl]
  linarith

theorem slack_v (j : Fin 5) (hB : B = 10 ^ 8 * exp 400) (hℓ : 10 ^ 12 * B ≤ ℓ) (hd : d = exp ℓ)
    (hr : r = d / q) (hr0 : 0 < r) (hthr : (1-1/10^7)*ℓ/2 ≤ q * exp (-r)) (hrℓ : r ≤ ℓ)
    (hR : R = r * (1 + Steps44.v j / (2 * ℓ * (1 - 100 / ℓ))))
    (hk : (k : ℝ) ≤ 10 * d / ℓ ^ 3) (hA : A = B * exp (-R) * (1 + R)) :
    Steps44.z (Steps44.v j) - 1 / 10 ^ 5 ≤ Compose44.capLow q R (100 / ℓ) B 1 A k / ℓ := by
  have hv : 0 ≤ Steps44.v j ∧ Steps44.v j ≤ 4 := by
    fin_cases j <;> simp [Steps44.v] <;> norm_num
  exact slack hB hℓ hd hr hr0 hthr hrℓ hv.1 hv.2 hR hk hA

end Slack99

#print axioms Slack99.slack
#print axioms Slack99.slack_v


