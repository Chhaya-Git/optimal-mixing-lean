module
public import Scale71
public import Levels50Replay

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
def scale_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T b v ε : ℝ) (m J : ℕ) :=
  Centred45.residual G (exp ℓ) → Nonempty (G.State C) ∧
  (∀ {κ α c δ : ℝ}
    (_hJ : 0 < J) (_hc : 0 < c) (_hd : 0 < δ)
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (_inputs : Mean69.Scalars R T ℓ κ c α δ 140000 (ThresholdBD50.radius (Fintype.card V) ℓ)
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



open Scale71
variable {b v : ℝ}

def scale_error (n d : ℕ) (ℓ : ℝ) :=
  mean_error n d ℓ + 2*exp (-ScopeH50.size n d ℓ) + WeightedBP50.error n d ℓ

theorem off_band_scale
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d))
    (h : Shape (Fintype.card V) d ℓ (1/b) v) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.scale_mixing C ℓ R (T K) b v (2*Fintype.card V*unitCost v (1/b)) m J) ≤
        scale_error (Fintype.card V) d ℓ := by
  have he := off_band_moment H hm h.test
  unfold moment_error at he
  have he' := he.trans (add_le_add (le_refl _) (add_le_add (le_refl _) h.control))
  rw [← two_mul] at he'
  refine LawM50.combine d he' (LevelsBR50.probability H.range hm) ?_
  intro G _ ht hjs spec
  obtain ⟨hn,hc⟩ := ht spec
  refine ⟨hn,?_⟩
  intro κ α c δ hJ hf hd
  exact hc hJ hf hd (by norm_num : (0:ℝ) ≤ 140000) hjs

#print axioms off_band_scale
end PaperB.Network

