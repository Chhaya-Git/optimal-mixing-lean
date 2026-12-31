module
public import CostL50

@[expose] public section

/-! A finite first-moment bound for the positive fraction in the full graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace PoorL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open TailO50 ScopeH50 EnsembleY50 DenominatorN50 ExponentL50 CostL50

theorem probability (H : Data (Fintype.card V) d ℓ) (hm : Even (Fintype.card V*d))
    (hq : 0 < Fintype.card C) (hs : 0 ≤ s) (hr : 0 ≤ rate d (Fintype.card C) k s)
    (p : ℝ) :
    uniform d (fun G : Network V => ¬BoundsE50.Poor G C p k) ≤
      exp (cost (Fintype.card V) d (Fintype.card C) k s p) := by
  obtain ⟨m,h⟩ := hm
  rw [← two_mul] at h
  have hv := Nat.cast_pos.mp H.hn
  have hd := Nat.cast_pos.mp H.hd
  have hm' : 0 < m := by have := Nat.mul_pos hv hd; omega
  have ht : 0 < volume (Fintype.card V) d m := by unfold volume; positivity
  have hu := PriceL50.bound hq hm' h
  have he := OrdersBoundA50.bound H h (mul_nonneg ht.le (exp_pos _).le) hu hq hs hr p
  rw [CostL50.expand hq h] at he
  exact le_of_mul_le_mul_right he ht

end PoorL50
#print axioms PoorL50.probability
