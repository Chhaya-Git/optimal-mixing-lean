module
public import Found70

@[expose] public section

/-! Using a discrete moment to verify the missing-colour estimate. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
def moment_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T b v ε : ℝ) (m J : ℕ) :=
  Centred45.residual G (exp ℓ) → Nonempty (G.State C) ∧
  (∀ {C₀ : ℝ} {κ α c δ : ℝ}
    (_hJ : 0 < J) (_hc : 0 < c) (_hd : 0 < δ)
    (_h₀ : 0 ≤ C₀) (_js : Cut62.JS G ℓ C₀ (exp ℓ / Fintype.card V))
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (_inputs : Mean69.Scalars R T ℓ κ c α δ C₀ (ThresholdBD50.radius (Fintype.card V) ℓ)
      (ThresholdBD50.limit ℓ) (Fintype.card V) (2*m*(J-1):ℕ) (Fintype.card V/exp ℓ) b v ε),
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


open Moment70
variable {k p : ℕ} {b v ε a u ρ : ℝ}

def moment_error (n d k p : ℕ) (ℓ b ρ a : ℝ) :=
  mean_error n d ℓ + (exp (-ScopeH50.size n d ℓ) + err n d k p (1/b) ρ a)

theorem off_band_moment
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d))
    (h : Test (Fintype.card V) d k p ℓ (1/b) v ε a u ρ) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.moment_mixing C ℓ R (T K) b v ε m J) ≤
        moment_error (Fintype.card V) d k p ℓ b ρ a := by
  have e : EnsembleY50.uniform d (fun G : Network V =>
      ¬ (Centred45.residual G (exp ℓ) → Mean69.Miss G (exp ℓ) (1/b) v ε)) ≤
      exp (-ScopeH50.size (Fintype.card V) d ℓ) +
        err (Fintype.card V) d k p (1/b) ρ a := by
    refine le_trans (UnionH50.two d ?_) (add_le_add
      (PairsP50.probability H.range.data) (Moment70.estimate h))
    intro G hf
    push Not at hf
    by_cases hg : CutsC50.Lower G ℓ 1024
    · exact Or.inr ⟨hg,hf.2⟩
    exact Or.inl ⟨hf.1,hg⟩
  refine LawM50.combine d (off_band_mean H hm) e ?_
  intro G _ h₁ h₂ spec
  obtain ⟨hn,hc⟩ := h₁ spec
  refine ⟨hn,?_⟩
  intro C₀ κ α c δ hJ hc₀ hd h₀ js hκ hk ha hsmall hbudget hδ inputs
  have he : 10^12 ≤ exp ℓ := by linarith only [H.min,add_one_le_exp ℓ]
  have hp : (↑(2*m*(J-1):ℕ):ℝ) ≤ Fintype.card V /4096 := by
    have h' : (4096:ℝ) ≤ ℓ := by linarith only [H.min]
    linarith only [mul_le_mul_of_nonneg_right h'
      (show 0 ≤ (↑(2*m*(J-1):ℕ):ℝ)+1 by positivity),H.pins]
  exact hc hJ hc₀ hd h₀ js hκ hk ha hsmall hbudget hδ (h₂ spec) he hp inputs
#print axioms off_band_moment
end PaperB.Network

