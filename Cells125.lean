module
public import Main116

@[expose] public section

/-! Finite cells in a probability space. Tilted masses need not sum to one. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {Ω I : Type} [Fintype Ω] {p X : Ω → ℝ} {Y : Ω → I} {S : Finset I} {r : I → ℝ}

def atom125 (p : Ω → ℝ) (Y : Ω → I) (i : I) :=
  ∑ w, if Y w = i then p w else 0

def bad125 (p X : Ω → ℝ) (G : Ω → Prop) (a : ℝ) :=
  ∑ w, if G w ∧ X w ≤ a then p w else 0

def shift125 (p X : Ω → ℝ) := fun w => p w * X w

def sq125 (p X : Ω → ℝ) := ∑ w, p w * (X w)^2

theorem atom_nonneg125 (hp : Law p) (Y : Ω → I) (i : I) : 0 ≤ atom125 p Y i :=
  sum_nonneg fun w _ => ite_nonneg (hp.nn w) le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.atom_nonneg125
