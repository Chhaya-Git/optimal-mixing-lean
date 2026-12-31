module
public import TestU50

@[expose] public section

/-! The colour test needs accuracy only n/ℓ²⁴, even though the
colour classes themselves may be much smaller. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ObserveU50
namespace MarginU50
set_option maxHeartbeats 2200000
variable {V : Type*} [Fintype V] {ℓ δ u : ℝ}

lemma power (hl : 10^36 ≤ ℓ) {k : ℕ} (hk : k ≤ 100) :
    10^6 * ℓ^k ≤ exp ℓ := by
  have hp : 1 ≤ ℓ := by linarith
  calc
    _ ≤ ℓ * ℓ^k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ℓ^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := (pow_le_pow_right₀ hp (by omega : k+1 ≤ 1024)).trans (Spread50.growth hl)

variable (hl : 10^36 ≤ ℓ) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
include hl hn

lemma margins : 0 < rate V ℓ ∧ rate V ℓ ≤ scale V ℓ ∧
    2*(1+exp ℓ)^3 ≤ rate V ℓ ∧ 8 * bound V ℓ * Fintype.card V ≤ (rate V ℓ)^2/128 := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 := Real.one_le_exp_iff.mpr (show 0 ≤ ℓ by linarith)
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  unfold rate scale bound
  refine ⟨by positivity, div_le_div_of_nonneg_left hn'.le (by linarith)
    (le_self_pow₀ h1 (by decide : 24 ≠ 0)), ?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h3 := pow_le_pow_left₀ (by positivity) (show 1+exp ℓ ≤ 2*exp ℓ by linarith) 3
    have h4 : 16*ℓ^24 ≤ exp ℓ := by
      linarith only [power hl (by decide : 24 ≤ 100),show 0 ≤ ℓ^24 by positivity]
    have h5 := pow_le_pow_right₀ h2 (by decide : 4 ≤ 6)
    linarith only [hn,h5,mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ℓ^24),
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ exp ℓ ^ 3)]
  field_simp
  linarith only [power hl (by decide : 49 ≤ 100),show 0 ≤ ℓ^49 by positivity]

lemma price (hu : 0 ≤ u) (hu' : u ≤ ℓ^2)
    (hd : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ) :
    13 * exp ℓ * (2*u * (64 * (δ+exp ℓ))) ≤ rate V ℓ / 64 := by
  have h1 : 1 ≤ ℓ := by linarith
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  have h2 := (Allowance50.margins hl (Allowance50.wide hl) hn).2.2
  let a := Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ
  have h3 : 0 ≤ a := (exp_pos _).le.trans h2
  calc
    _ ≤ 13 * exp ℓ * (2*u * (64 * (2*a))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      unfold a
      linarith only [hd,h2]
    _ ≤ 13 * exp ℓ * (2*ℓ^2 * (64 * (2*a))) := by gcongr
    _ ≤ _ := by
      unfold a Allowance50.cutoff rate
      field_simp
      linarith only [power hl (by decide : 13 ≤ 100),show 0 ≤ ℓ^13 by positivity]

end MarginU50
#print axioms MarginU50.margins
#print axioms MarginU50.price
