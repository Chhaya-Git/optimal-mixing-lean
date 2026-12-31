module
public import Band73
public import Error73

@[expose] public section

/-! Failure probability for the ordinary pointwise mixing statement, given a spectral tail. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
open Error73
def mixes (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (d : ℕ) (ℓ : ℝ) :=
  Nonempty (G.State C) ∧
  (∃ L : ℝ, 0 < L ∧ L ≤ 10^12*(d:ℝ)^3*ℓ^14 ∧
    let B := Fintype.card V * log (Fintype.card C)
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (10000*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (10000*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η))


theorem mixing_tail
    {w : ℝ} (hw : 0 ≤ w) (h : Error73.deg w ≤ ℓ) (he : exp ℓ = (d:ℝ))
    (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (hl : Error73.lower ℓ w ≤ (d:ℝ)/Fintype.card C)
    (hu : (d:ℝ)/Fintype.card C ≤ RangeF50.limit ℓ)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V => ¬G.mixes C d ℓ) ≤
        EnsembleY50.uniform d (fun G : Network V => ¬Centred45.residual G d) +
        10^30*(d:ℝ)^10/Fintype.card V := by
  have hw' := Error73.window hw h he hs (Fintype.card_pos (α:=C)) hl hu
  have hb := (off_band_explicit hw' hm).trans (Error73.Price.controlled hw'.data)
  refine le_trans (UnionH50.two d ?_) (add_le_add (le_refl _) hb)
  intro G hn
  by_cases hr : Centred45.residual G d
  · exact Or.inr fun hc => hn (hc (he.symm ▸ hr))
  exact Or.inl hr
#print axioms mixing_tail
end PaperB.Network

