module
public import Mix111

@[expose] public section

/-! The fixed letter b supplies its row and column, and neither appears
among the remaining letters of the word. -/
noncomputable section
namespace PaperB.Overlap107
variable {q d : ℕ}

def both111 (a b : Cell q) (z : Fin d → Cell q) :=
  valid a (Fin.cons b z) ∧ (∀ i, (z i).1 ≠ b.1 ∧ (z i).2 ≠ b.2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.both111
