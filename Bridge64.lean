module
public import Graph63
public import NetworkF50

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}

/-- Simultaneous graph events independent of any signed comparison. -/
def basic64 (G : Network V) (C : Type*) [Fintype C] (m J : ℕ) (ℓ K : ℝ) :=
  ¬PairsP50.failure G ℓ ∧
  CoverH50.all G (Fintype.card C) ℓ R (ChooseH50.slack ℓ K R) (T K) ∧
  ∃ k N : ℕ, GridD50.params ℓ B k N ∧
    ¬RandomR50.failure G C (2*m*(J-1)) (RangeF50.threshold ℓ) k N (exp ℓ) (99/100) ℓ B

def ready64 (G : Network V) (C : Type*) [Fintype C] (d m J : ℕ) (ℓ K : ℝ) :=
  ((G.basic64 C m J ℓ K ∧
   SparseM50.small (2*ChoicesM50.threshold ℓ) (DensityM50.fraction d ℓ) G) ∧
    unicyclic G ∧ few G) ∧ BoundsE50.Poor G C (99/100) (RangeF50.threshold ℓ)

omit [Nonempty V] [Nonempty C] in
lemma weight64 (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K) :
    Fintype.card C * exp (-Frame45.ratio (Fintype.card C) ℓ) ≤ K*ℓ := by
  rw [Frame45.ratio,H.degree,← neg_div]
  exact H.window

omit [Nonempty V] [Nonempty C] in
lemma band64 (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K) :
    BandH50.Band (Fintype.card V) d (Fintype.card C) ℓ K R
      (ChooseH50.slack ℓ K R) (T K) ∧ 1/ℓ ≤ ChooseH50.slack ℓ K R := by
  have he : Frame45.ratio (Fintype.card C) ℓ = BandH50.ratio d (Fintype.card C) :=
    by rw [Frame45.ratio,H.degree]; rfl
  have h₁ := H.off_data.lower
  have h₂ := H.off_data.upper
  have hw := weight64 H
  rw [he] at h₁ h₂ hw
  exact ChooseH50.band H.pos hr' H.range.data H.colors h₁ h₂ hw H.large

end PaperB.Network
