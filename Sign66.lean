module
public import Sums66

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Join66
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open Transport50 Background54
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ R T c α δ : ℝ} {h : ℕ}

def Inputs (G : Network V) (U : Finset V) (R T ℓ κ c α δ C₀ J₀ j₀ : ℝ)
    (σ : G.State C) (f : G.State C → ℝ) :=
  let g := pull U σ f
  let n := (Fintype.card (Pins50.Space G U σ):ℝ)
  let u := κ*ℓ
  let p := Lift52.price ℓ κ
  Rates49.energy u g = 2*n → Forms50.second u g ≤ n*δ →
    ∃ b W a k z A₀ : ℝ,
      4 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
      0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
      a + A₀*(8/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
      ∀ i t, Remain g u b i t ℓ C₀ J₀ j₀ a k z (A₀*charge g u b T ℓ i t)


theorem stars [Nonempty V] {f : G.State C → ℝ}
    (H : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2)
    (y : CutsC50.Lower G ℓ 1024) (v : UpperX50.Upper G ℓ 1024)
    (sp : Spatial G ℓ C₀ J₀ j₀) (spec : Centred45.residual G (exp ℓ))
    (inp : Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ σ f) :
    Signs61.Stars G U R T ℓ κ c α δ σ f := by
  intro e d
  obtain ⟨b,W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := inp e d
  refine ⟨b,W,a,k,z,A₀,by linarith,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,?_⟩
  exact fun i t => site _ _ _ i t H hc hh y v sp spec hb (h₁₂ i t)
#print axioms stars

end Join66
