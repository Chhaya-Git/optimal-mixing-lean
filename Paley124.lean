module
public import First124
public import Graph124

@[expose] public section

/-! A quantitative lower bound in the uniform simple graph model from two pairing moments. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50
variable {V : Type} [Fintype V] {d q m : ℕ} {ε : ℝ}

variable [Nonempty V]

theorem graph_paley124 (e : Deals V d m) (hd : 0 < d) (hq : 0 < q)
    (hm : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V) (he : ε ≤ 1/(2*(q:ℝ))) (r : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : a ≤ exp (-r) * moment118 e q ε 1)
    (h₂ : exp (-(2*r)) * moment118 e q ε 2 ≤ b) :
    (a*simpleCost124 d q)^2/(4*b) ≤ EnsembleY50.uniform d
      (fun G : Network V => a*simpleCost124 d q/2 ≤ exp (-r)*Z115 q ε G) := by
  have hp : 0 < simpleCost124 d q := exp_pos _
  have hh := (mul_le_mul_of_nonneg_right h₁ hp.le).trans
    (clean_lower124 e hq hm hbig he r)
  have hu := (clean_square124 e q ε r).trans h₂
  exact (finite_paley123 (fun σ => exp (-r)*cleanCount124 e σ q ε)
      (mul_pos ha hp) hb hh hu).trans
    (clean_graph124 hd hm hn e q ε r (half_pos (mul_pos ha hp)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.graph_paley124
