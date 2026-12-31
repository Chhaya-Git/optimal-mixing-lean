module
public import Check69
public import Target50Replay

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Mean69
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
open Vacant67 Smooth68
variable {a k g T A₀ v h₀ X₀ : ℝ}


variable {R c α δ ε : ℝ}
def Scalars (R T ℓ κ c α δ C₀ J₀ j₀ n X₀ h₀ b v ε : ℝ) :=
  let u := κ*ℓ
  let p := Lift52.price ℓ κ
    ∃ W a k z A₀ : ℝ,
      4 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
      0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
      a + A₀*(8/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
      Check b ℓ C₀ J₀ j₀ a k z A₀ T n X₀ h₀ v ε





theorem main [Nonempty V] (h : Miss G (exp ℓ) (1/b) v ε)
    (hres : Centred45.residual G (exp ℓ))
    (hd : 10^12 ≤ exp ℓ)
    (hdeg : ∀ x, ((G.nb x).card:ℝ) ≤ exp ℓ)
    (hx : (Uᶜ.card:ℝ) ≤ X₀) (hX : X₀ ≤ Fintype.card V /4096)
    (ht : Rare44.mass (RegularB50.triangle G) ≤ h₀) (hh : h₀ ≤ Fintype.card V/4096)
    (hc : Scalars R T ℓ κ c α δ C₀ J₀ j₀ (Fintype.card V) X₀ h₀ b v ε) :
    Smooth68.Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ σ := by
  obtain ⟨W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,ha,hk,hz,hA,h₆,h₇,hp⟩ := hc
  exact ⟨b,W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,ha,hk,hz,hA,h₆,h₇,
    fun i t => certify h hres hd hb hdeg hx hX ht hh hp i t⟩
#print axioms main
end Mean69
