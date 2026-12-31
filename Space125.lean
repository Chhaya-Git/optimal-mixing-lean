module
public import Main124
public import Cells125

@[expose] public section

/-! A canonical probability space for every size. Only sizes with even nd enter any limit. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter SlotsBF50 EdgeBL50
variable {d q n : ℕ} {ε : ℝ}


abbrev space125 (d n : ℕ) := Equiv.Perm (Fin n × Fin d)

theorem size125 (h : Even (n*d)) : Fintype.card (Fin n)*d = 2*(n*d/2) := by
  rw [Fintype.card_fin,Nat.two_mul_div_two_of_even h]

def deal125 (h : Even (n*d)) : Deals (Fin n) d (n*d/2) :=
  Fintype.equivOfCardEq (SlotsBF50.size (size125 h))

def normalized125 (d q : ℕ) (ε : ℝ) (n : ℕ) (σ : space125 d n) :=
  if h : Even (n*d) then
    balancedCount118 (deal125 h) σ q ε / moment118 (deal125 h) q ε 1 else 0

def simple125 (d n : ℕ) (σ : space125 d n) :=
  if h : Even (n*d) then Simple (source ((deal125 h).trans σ)) univ else False

theorem even_eventually125 (d : ℕ) : ∀ᶠ n in evenSizes115 d, Even (n*d) := by
  filter_upwards [evenSizes115.room d] with n hn
  obtain ⟨m,hm⟩ := hn.2
  exact ⟨m,hm.trans (two_mul m)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.size125
#print axioms PaperB.Overlap107.even_eventually125
