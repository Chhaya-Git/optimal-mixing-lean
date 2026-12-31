module
public import Lipschitz151
public import SpreadStep151

@[expose] public section

/-! Variance from a deterministic start on any regular graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {d : ℕ}

theorem spread151 (hn : 0 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    {f : G.State C → ℝ} (hf : lip139 1 f) (k : ℕ) (x : G.State C) :
    G.heat^[k] (fun y => f y ^ 2) x - (G.heat^[k] f x)^2 ≤
      (k:ℝ) * ((1+(d:ℝ)/Fintype.card V)^k)^2 :=
  spread_of151 hn (le_add_of_nonneg_right (by positivity)) (expand151 hn hr hf) k x

end PaperB.Overlap107
#print axioms PaperB.Overlap107.spread151
