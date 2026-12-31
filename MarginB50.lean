module
public import BulkB50

@[expose] public section

/-! Vanishing cost of the two tests jointly. -/
noncomputable section
open scoped Classical
open Finset Real SparseS50
namespace MarginB50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {ℓ δ u : ℝ}

open MarginS50

variable (hl : 10^36 ≤ ℓ) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
include hl hn

lemma values : 8 * (Fintype.card V * error V ℓ) ≤ beta V ℓ/ℓ := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 := Real.one_le_exp_iff.mpr (show 0 ≤ ℓ by linarith)
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  have h3 := pow_le_pow_left₀ (by positivity) (show 1+exp ℓ ≤ 2*exp ℓ by linarith) 2
  have h4 : 64 * ℓ^9 ≤ exp ℓ := by
    linarith only [MarginU50.power hl (by decide : 9 ≤ 100),show 0 ≤ ℓ^9 by positivity]
  have h5 := pow_le_pow_right₀ h2 (by decide : 5 ≤ 6)
  unfold error beta
  field_simp
  linarith only [hn,h5,mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ exp ℓ ^ 2 * ℓ^9),
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ exp ℓ ^ 4)]

lemma price (hu : 0 ≤ u) (hu' : u ≤ ℓ^2)
    (hd : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ) :
    8 * exp ℓ * (2*u * (64 * (δ+exp ℓ))) ≤ beta V ℓ / ℓ := by
  have h1 : 1 ≤ ℓ := by linarith
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  have h2 := (Allowance50.margins hl (Allowance50.wide hl) hn).2.2
  let a := Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ
  have h3 : 0 ≤ a := (exp_pos _).le.trans h2
  calc
    _ ≤ 8 * exp ℓ * (2*u * (64 * (2*a))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      unfold a
      linarith only [hd,h2]
    _ ≤ 8 * exp ℓ * (2*ℓ^2 * (64 * (2*a))) := by gcongr
    _ ≤ _ := by
      unfold a Allowance50.cutoff beta
      field_simp
      linarith only [hl,le_self_pow₀ h1 (by decide : 6 ≠ 0)]

end MarginB50
#print axioms MarginB50.values
#print axioms MarginB50.price
