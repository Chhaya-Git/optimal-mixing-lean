module
public import PoorL50

@[expose] public section

noncomputable section
namespace PaperB.Redraw93
open Real

def mean105 (d q : ℕ) : ℝ := (q:ℝ)*exp (-((d:ℝ)/q))
def cutoff105 (d q : ℕ) : ℕ := ⌊mean105 d q /100⌋₊

end PaperB.Redraw93
