module
public import TargetBN50

@[expose] public section

/-! The spatial comparison with nonemptiness and connectivity derived on the centred spectral event. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
def target_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T : ℝ) (m J : ℕ) :=
  Centred45.residual G (exp ℓ) → Nonempty (G.State C) ∧
  (∀ {C₀ : ℝ} {κ α c δ : ℝ}
    (_hJ : 0 < J) (_hc : 0 < c) (_hd : 0 < δ)
    (_h₀ : 0 ≤ C₀) (_js : Cut62.JS G ℓ C₀ (exp ℓ / Fintype.card V))
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (_inputs : ∀ U : Finset V, sparseClosed G.nb (2*ChoicesM50.threshold ℓ) Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, Join66.Inputs G U R T ℓ κ c α δ C₀
        (ThresholdBD50.radius (Fintype.card V) ℓ) (ThresholdBD50.limit ℓ) i f),
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+((20 * √(exp ℓ)/(κ*ℓ)+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (κ*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (κ*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η))


def target_error (n d : ℕ) (ℓ : ℝ) := few_error n d ℓ + TargetBN50.error n d ℓ

theorem off_band_target
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.target_mixing C ℓ R (T K) m J) ≤ target_error (Fintype.card V) d ℓ := by
  refine LawM50.combine d (off_band_few H hm) (TargetBN50.probability H.range hm) ?_
  intro G _ h₁ h₂ spec
  obtain ⟨hn,hc⟩ := h₁ spec
  exact ⟨hn,hc (h₂ (H.degree ▸ spec))⟩

end PaperB.Network
#print axioms PaperB.Network.off_band_target
