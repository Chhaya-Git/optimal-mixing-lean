module
public import Scale104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}

open Flags.Secant.Adaptive AtomBudget50 EnsembleY50
variable {U : Finset V} {n N : ℕ}

def extra104 (G : Network V) (K ℓ : ℝ) :=
  UpperX50.Upper G ℓ 1024 ∧
  Join66.Spatial G ℓ 140000 (ThresholdBD50.radius (Fintype.card V) ℓ) (ThresholdBD50.limit ℓ) ∧
  missing104 G K ℓ ∧ mass (RegularB50.triangle G) ≤ (Fintype.card V:ℝ)/exp ℓ

end PaperB.Redraw93
