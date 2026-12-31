module
public import Pinned106
public import LocalBound106

@[expose] public section

/-! The rate and the redraw share one scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Graph49 Forms50
open PaperB.Fibres High105 Spectral45 Flags.Secant.Adaptive Pins50 Transport50
open Moment50
namespace HighMoment106
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ c α δ : ℝ} {m h : ℕ}


def ListEstimate (V C : Type*) [Fintype V] [Fintype C] : Prop :=
  ∀ {G A : Network V} {L : V → Finset C} {ℓ κ : ℝ} {m : ℕ},
    Frame G L ℓ (κ*ℓ) →
    (Fintype.card C:ℝ) ≤ 2*exp ℓ →
    exp ℓ ^ 6 ≤ Fintype.card V →
    bilinear G (exp ℓ) → expansion G (exp ℓ) →
    (∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2) →
    (∀ y, G.nb y ⊆ A.nb y) →
    1 ≤ κ → κ ≤ ℓ^4 →
    (∀ y, ((A.nb y).card : ℝ) ≤ exp ℓ) → 4 * exp ℓ ^ 2 ≤ m →
    let w := Feasible49.weight A G (Fintype.card C) ℓ
    (∀ U, feasible A.near U m w) ∧
    (∀ f : LState G L → ℝ, 7/8 * energy (κ*ℓ) f ≤
      ChargeG50.lost (κ*ℓ) f (fun _ _ => coarse105 (κ*ℓ) ℓ) + 4 * diagonal (κ*ℓ) f +
      300 * Derivative49.form (κ*ℓ) f w)

end HighMoment106
