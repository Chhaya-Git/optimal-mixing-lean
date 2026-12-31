module
public import StubsN50

@[expose] public section

/-! A lower bound on the exact number of simple regular networks with ordered neighbours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace DenominatorN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

def volume (n d m : ℕ) := exp (-(m:ℝ))*((n:ℝ)*d)^m

theorem lower (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hs : (d:ℝ)^2 ≤ Fintype.card V) (h : Fintype.card V*d = 2*m) :
    volume (Fintype.card V) d m ≤ (ensemble V d).card * (d.factorial:ℝ)^Fintype.card V *
      exp (8*Fintype.card V) := by
  have h₀ : ModeY50.Data (Fintype.card V) d (GraphY50.all V).card m :=
    ⟨by omega,by omega,DegreeY50.complete,h⟩
  rw [EnsembleY50.card]
  refine StubsN50.bound h (by omega) (Nat.cast_nonneg _) ((MassN50.lower h₀ hs).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (LayerN50.layer hd hn h) (exp_pos _).le) (by positivity)

theorem data (H : ScopeH50.Data (Fintype.card V) d ℓ) (h : Fintype.card V*d = 2*m) :
    volume (Fintype.card V) d m ≤ (ensemble V d).card * (d.factorial:ℝ)^Fintype.card V *
      exp (8*Fintype.card V) :=
  lower (Nat.cast_pos.mp H.hd) (TinyM50.order H) H.graph h

end DenominatorN50
#print axioms DenominatorN50.lower
#print axioms DenominatorN50.data
