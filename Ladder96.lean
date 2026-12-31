module
public import Early96
public import Aggregate96
public import Select96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

variable {d ℓ B H H' v : ℝ}

/-- Real parameters still to be chosen from the graph estimates. Each
successive list threshold is half the preceding one. The last allowed
fraction can be rounded up to avoid overshooting the grid. -/
structure Ladder96 (ℓ B : ℝ) where
  N : ℕ
  v : ℝ
  a : ℕ → ℝ
  H : ℝ
  K : ℝ
  first : ℝ
  last : ℝ
  count : (N:ℝ)+1 ≤ ℓ
  pos : 0 < v
  cutoff : ∀ j ≤ N, 80*log ℓ ≤ 1/(2^j*v)
  minfrac : ∀ j ≤ N, 1/(2*ℓ^13) ≤ a j
  decay : ∀ j < N, a j ≤ 1/(4:ℝ)^j
  endfrac : a N ≤ 1/ℓ^13
  cost : 5*v+2/ℓ^13 ≤ H/(2*ℓ)
  Hge : 1 ≤ H
  Kge : 0 ≤ K
  first_big : 2 ≤ first
  wide : ℓ ≤ K*first
  first_mean : 2*first ≤ ℓ*exp (-(B+10+4*(2*H)))/2
  last_mean : 2*last ≤ ℓ*exp (-(B+10+4*(2*K)))/2
  last_big : 80*log ℓ ≤ last
  order : last ≤ first

namespace Ladder96
variable (P : Ladder96 ℓ B)

def level (j : ℕ) := 1/(2^j*P.v)
def levels := (range (P.N+1)).image P.level

theorem levels_bound : (P.levels.card:ℝ) ≤ ℓ := by
  apply (Nat.cast_le.mpr (card_image_le (s:=range (P.N+1)) (f:=P.level))).trans
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact P.count

/-- The remaining pointwise input for the first set of redraws.
It is only required at assignments with few initially short lists. -/
def smallMeans (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (s : V → C) :=
  ∀ j ≤ P.N, (((tested s blank Z).filter
    (low G blank A Z m (P.level j) s)).card:ℝ) ≤ P.a j * Fintype.card V

theorem gridCounts (h : Frame96 G A Z d ℓ B)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/(d*ℓ^10))
    (hb : P.smallMeans G blank A Z m s)
    (hr : ∀ u ∈ P.levels, |∑ x ∈ tested s blank Z, gridError G blank A Z m u x s| ≤
      Fintype.card V/ℓ^20) :
    ∀ j ≤ P.N, ((marked G blank A Z (P.level j) s).card:ℝ) ≤ 2*P.a j*Fintype.card V := by
  intro j hj
  have hj' : P.level j ∈ P.levels :=
    mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  exact aggregate_grid h.large h.degree hz h.masks (P.cutoff j hj) (P.minfrac j hj)
    (hr _ hj') (hb j hj)

end Ladder96
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Ladder96.levels_bound
#print axioms PaperB.Redraw93.Ladder96.gridCounts
