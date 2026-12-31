module
public import DealScore90

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset Real

variable {V α : Type*} [DecidableEq α]

/-- The number of required colours whose sole occurrence in the neighbourhood
of x is at a vertex in F. -/
def released (G : Network V) (c : V → α) (F : Finset V) (R : V → Finset α) (x : V) : ℕ :=
  ((R x).filter fun i => neighbourCount G c x i = 1 ∧
    neighbourFlexible G c F x i = 1).card

theorem released_zero (G : Network V) (c : V → α) (R : V → Finset α) (x : V) :
    released G c ∅ R x = 0 := by
  simp [released, neighbourFlexible]

/-- On coverage, an upper bound for the total number of released colours
gives a lower bound for the product of the vertex scores. -/
theorem score_lower (G : Network V) (c : V → α) (F Y : Finset V)
    (R : V → Finset α) {L : ℝ}
    (hh : ∀ x ∈ Y, ∀ i ∈ R x, 0 < neighbourCount G c x i)
    (hu : (∑ x ∈ Y, (released G c F R x : ℝ)) ≤ L) :
    exp (-L) ≤ ∏ x ∈ Y, vertexScore G c F R x := by
  have h (x : V) (hx : x ∈ Y) :
      vertexScore G c F R x = exp (-(released G c F R x : ℝ)) := by
    rw [vertexScore, ite_eq_left (hh x hx)]
    rfl
  rw [prod_congr rfl h, ← Real.exp_sum, sum_neg_distrib]
  exact exp_le_exp.mpr (neg_le_neg hu)

end PaperB.Penalty87

#print axioms PaperB.Penalty87.released_zero
#print axioms PaperB.Penalty87.score_lower
