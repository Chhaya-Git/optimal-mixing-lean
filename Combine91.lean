module
public import Basic91
public import Flags91
public import Overhead91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84 EnsembleY50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
    {d M Q m : ℕ} {ℓ C₀ B z : ℝ}

/-- Weighted contribution of any admissible partial colouring and flag
set. The tested set and the graph have both been averaged out. -/
theorem CountSetup.local_weight (a : CountSetup V α d M Q m ℓ C₀ B z)
    (c : V → α) (blank : α) (F : Finset V)
    (adm : Admissible Q m ℓ C₀ B z c blank F) :
    uniform d (truncatedEvent d c blank F (firstSize c blank F z) (2*B*F.card) ℓ) ≤
      exp (beforeUnion V α d M Q ℓ z) * dataWeight blank (3*ℓ) c * exp (-(3*ℓ)*F.card) := by
  apply (truncated_profile c blank F (firstSize c blank F z) (2*B*F.card)
    a.edges a.size adm.inside a.palette a.shrink a.large a.maxQ a.scale
    a.largeLog a.pos a.degree a.lower a.upper adm.outside a.c0 adm.deficit).trans
  rw [proper_cost_eq c blank M a.active_real.1, data_weight_eq c blank _ a.active_real.1]
  simp only [← exp_add,exp_le_exp]
  have hp := a.vertex_price c blank F adm
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB := a.nonnegB
  have hd : 0 < (d:ℝ) := by linarith only [a.degree,a.pos]
  have hc := absorb91 hn a.pos.le hd (Nat.cast_nonneg (exterior c blank).card)
    (Nat.cast_nonneg F.card) a.nonnegZ (show 0 ≤ 2*B*F.card by positivity) hB le_rfl
    (k:=testedSize c blank F B z) (by unfold testedSize firstSize;ring)
    adm.enough a.gain a.gainF a.cost
  simp only [profileExponent,beforeUnion,overhead,fractionOf,testedSize] at hp hc ⊢
  linear_combination hp + hc

end PaperB.Penalty87
#print axioms PaperB.Penalty87.CountSetup.local_weight
