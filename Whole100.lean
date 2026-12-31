module
public import Main99

@[expose] public section

namespace PaperB.Redraw93

/-- All admissible assignments, with no blank sites. -/
abbrev Whole100 {V C : Type*} (G : Network V) (A : V → Finset (Option C)) :=
  {z : V → Option C // Admissible G none A z ∧ ∀ x, z x ≠ none}

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Whole100
