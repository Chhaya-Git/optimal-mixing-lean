module
public import Pass68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open Transport50 Background54
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ R T c α δ : ℝ} {h : ℕ}

def Inputs (G : Network V) (U : Finset V) (R T ℓ κ c α δ C₀ J₀ j₀ : ℝ)
    (σ : G.State C) :=
  let u := κ*ℓ
  let p := Lift52.price ℓ κ
    ∃ b W a k z A₀ : ℝ,
      4 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
      0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
      a + A₀*(8/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
      ∀ i t, Probe b ℓ C₀ J₀ j₀ a k z A₀ T G U σ i t




theorem give {f : G.State C → ℝ}
    (hw : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (e : Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ σ) :
    Vacant67.Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ σ f := by
  intro _ _
  obtain ⟨b,W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,ha,hk,hz,hA,h₆,h₇,hp⟩ := e
  exact ⟨b,W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,ha,hk,hz,hA,h₆,h₇,
    fun i t => pass _ _ _ _ _ hb hw (hp i t)⟩
#print axioms give

end Smooth68
