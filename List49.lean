module
public import Budget49

@[expose] public section

/-! Deterministic list-graph theorem with explicit constants.
All terms use counting measure and all directed changes. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Spectral45 Rates49 Graph49
open Flags.Secant.Adaptive
namespace List49
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {m : ℕ}
    (H : Frame G L ℓ K)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hsub : ∀ y, G.nb y ⊆ A.nb y)
    (hκ : 1 ≤ κ) (hk : κ ≤ ℓ^4)
include H hn hb he hban hsub hκ hk

theorem weighted (f : LState G L → ℝ) :
    shortMass (κ*ℓ) ℓ f ≤ empirical (κ*ℓ) ℓ f + 1/8 * energy (κ*ℓ) f +
      300 * κ * Derivative49.form (κ*ℓ) f (Feasible49.weight A G (Fintype.card C) ℓ) := by
  obtain ⟨hc,hl,_⟩ := Budget49.bound H hκ hk
  exact (Graph49.weighted H hn hb he hban hsub hc hκ f).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (energy_nn _ _))) le_rfl)

/-- The same weights are feasible for every set U and valid for
all functions and lists satisfying the stated bounds. -/
theorem list (hd : ∀ y, ((A.nb y).card : ℝ) ≤ exp ℓ) (hm : 4 * exp ℓ ^ 2 ≤ m) :
    let w := Feasible49.weight A G (Fintype.card C) ℓ
    (∀ U, feasible A.near U m w) ∧
    (∀ f : LState G L → ℝ, 7/8 * energy (κ*ℓ) f ≤
      empirical (κ*ℓ) ℓ f + 4 * κ * diagonal (κ*ℓ) f +
      300 * κ * Derivative49.form (κ*ℓ) f w) := by
  obtain ⟨hc,hl,hm'⟩ := Budget49.bound H hκ hk
  refine ⟨Feasible49.feasible_weight H hc hd (hm'.trans hm),fun f => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl] : (7:ℝ)/8 ≤ 1 - loss κ ℓ)
    (energy_nn _ _)).trans (Graph49.list H hn hb he hban hsub hc hκ f)

end List49
#print axioms List49.weighted
#print axioms List49.list
