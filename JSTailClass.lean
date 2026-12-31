module
public import JSTailPool

@[expose] public section

/-! Failure of either reserve budget in one ordered pool. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset JSCore
variable {q : ℕ} {V : Type} [Fintype V]

def early (j : Fin q) {d : ℕ} (w : Word q d) : ℝ := count (fun b => b = (j,true)) w

def classBad (d : ℕ) (i j : Fin q) (a : ℝ) (p : Fin q → ℝ) (w : V → Word q d) : Prop :=
  (∑ v, early j (w v)) ≤ (27/10)*a*(Fintype.card V * (d*p j)) ∨
  (6/5)*a*(Fintype.card V * (d*p j)) ≤ ∑ v, risk i j (w v)

end PaperB.Overlap107.JSTail
