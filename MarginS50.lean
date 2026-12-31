module
public import LocalS50

@[expose] public section

/-! Numerical room for simultaneous selection at scale n/(d ℓ⁴). -/
noncomputable section
open scoped Classical
open Finset Real SparseS50
namespace MarginS50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {ℓ δ u : ℝ}

def error (V : Type*) [Fintype V] (ℓ : ℝ) := (1+exp ℓ)^2 / (beta V ℓ/2)

variable (hl : 10^36 ≤ ℓ) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
include hl hn

lemma values : 0 < beta V ℓ ∧ beta V ℓ ≤ tau V ℓ ∧
    4 * (Fintype.card V * error V ℓ) ≤ beta V ℓ/512 := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 := Real.one_le_exp_iff.mpr (show 0 ≤ ℓ by linarith)
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hd : ℓ^12 ≤ exp ℓ := (pow_le_pow_right₀ h1
    (by decide : 12 ≤ 1024)).trans (Spread50.growth hl)
  refine ⟨by unfold beta; positivity,?_,?_⟩
  · refine div_le_div_of_nonneg_left hn'.le (by positivity) ?_
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ ℓ^4 by positivity)]
  have h3 := pow_le_pow_left₀ (by positivity) (show 1+exp ℓ ≤ 2*exp ℓ by linarith) 2
  have h4 : 16384 * ℓ^8 ≤ exp ℓ := by
    linarith only [MarginU50.power hl (by decide : 8 ≤ 100),show 0 ≤ ℓ^8 by positivity]
  have h5 := pow_le_pow_right₀ h2 (by decide : 5 ≤ 6)
  unfold error beta
  field_simp
  linarith only [hn,h5,mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ exp ℓ ^ 2 * ℓ^8),
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ exp ℓ ^ 4)]

lemma price (hu : 0 ≤ u) (hu' : u ≤ ℓ^2)
    (hd : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ) :
    4 * exp ℓ * (2*u * (64 * (δ+exp ℓ))) ≤ beta V ℓ / 512 := by
  have h1 : 1 ≤ ℓ := by linarith
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  have h2 := (Allowance50.margins hl (Allowance50.wide hl) hn).2.2
  let a := Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ
  have h3 : 0 ≤ a := (exp_pos _).le.trans h2
  calc
    _ ≤ 4 * exp ℓ * (2*u * (64 * (2*a))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      unfold a
      linarith only [hd,h2]
    _ ≤ 4 * exp ℓ * (2*ℓ^2 * (64 * (2*a))) := by gcongr
    _ ≤ _ := by
      unfold a Allowance50.cutoff beta
      field_simp
      linarith only [hl,le_self_pow₀ h1 (by decide : 7 ≠ 0)]

end MarginS50
#print axioms MarginS50.values
#print axioms MarginS50.price
