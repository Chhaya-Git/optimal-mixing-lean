module
public import Nonneg68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)

open Vacant67
variable {a k g T A₀ : ℝ}

def Probe (b ℓ C₀ J₀ j₀ a k g A₀ T : ℝ)
    (G : Network V) (U : Finset V) (σ : G.State C) (i : C) (t : Pins50.Space G U σ) :=
  let L := 1/b
  let N := LocalU50.N (Pins50.free G U)
  ∃ z H p q β η : ℝ,
    0 < z ∧ z ≤ 1 ∧ 2*L ≤ z^2 ∧ 1 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ β ∧ 0 ≤ η ∧
    z+2304*L^2+4*z+2050*p+β ≤ a ∧
    4*z+6*(z+152*L)+16*(p+q)*L*H ≤ k ∧
    η ≤ g ∧ 2050*q ≤ A₀ ∧
    Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 L (p+q) ∧
        (∃ v y, 0 < y ∧ j₀*L ≤ y^2 ∧ v+2*y ≤ p ∧
          Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 (L/H) v) ∧
    (Background54.enough b T ℓ t i →
      ∃ (B : Star53.Space i t → Prop) (R δ W : ℝ),
        0 < W ∧ 2050*q*(8*L*R) ≤ W*η ∧ 2050*q*(4*L*δ^2*Fintype.card V) ≤ W*β ∧
        Ramp N B b R δ W ∧
        ∀ s, ¬ B s → Rich (exp ℓ) J₀ H L s b)

lemma charge_by {W q a b D E U β η : ℝ} (hW : 0 < W) (hq : 0 ≤ q)
    (hd : 0 ≤ D) (he : 0 ≤ E) (h : W*U ≤ a*D+b*E)
    (ha : 2050*q*a ≤ W*η) (hb : 2050*q*b ≤ W*β) :
    2050*q*U ≤ β*E+η*D := by
  apply le_of_mul_le_mul_left _ hW
  linarith only [mul_le_mul_of_nonneg_left h hq,mul_le_mul_of_nonneg_right ha hd,
    mul_le_mul_of_nonneg_right hb he]

end Smooth68
