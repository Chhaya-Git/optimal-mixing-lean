module
public import Main104

@[expose] public section
/-! Above the bounded-mean range b sets the list threshold.
The neighbourhood size and probability estimates use ℓ. -/
noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Cutoff45 Shape45 Geometry45 Boundary44
open Rare44 (ind ind_pos ind_neg ind_nonneg)
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ}

structure Frame (G : Network V) (L : V → Finset C) (ℓ b : ℝ) : Prop where
  min : 10^36 ≤ ℓ
  scale : 10000*ℓ ≤ b
  hq : 0 < Fintype.card C
  ratio : exp ℓ / Fintype.card C ≤ ℓ
  many : 100*b ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ / Fintype.card C))
  deg : ∀ y, ((G.nb y).card:ℝ) ≤ exp ℓ
  ball : BandSimple103.good G
  bans : ∀ y, ((univ \ L y).card:ℝ) ≤ ℓ^2

def region (G : Network V) (L : V → Finset C) (ℓ b : ℝ) (x : V)
    (s : LState G L) : Prop := inT G.nb (Frame45.short L b s) (Size45.D ℓ) 0 x

def centreDraw (G : Network V) (L : V → Finset C) (b : ℝ) (x z : V)
    (_ : Option (Fin 0 × V × V)) : Rare44.Experiment (LState G L) :=
  experiment L (U G z z x) (lim b)

def empirical (G : Network V) (L : V → Finset C) (ℓ b : ℝ) :=
  ∀ s : LState G L, Rare44.mass (Frame45.short L b s) ≤ (Fintype.card V:ℝ)/ℓ^16

omit [Fintype V] in
theorem subgraph {A : Network V} {M : V → Finset C} (F : Frame G L ℓ b)
    (h : ∀ y, A.nb y ⊆ G.nb y) (hM : ∀ y, ((univ \ M y).card:ℝ) ≤ ℓ^2) :
    Frame A M ℓ b :=
  ⟨F.min,F.scale,F.hq,F.ratio,F.many,
    fun y => (Nat.cast_le.mpr (card_le_card (h y))).trans (F.deg y),
    ⟨BandSimple103.sub h F.ball.1,BandSimple103.bounded_sub h F.ball.2⟩,hM⟩

end High105
#print axioms High105.subgraph
