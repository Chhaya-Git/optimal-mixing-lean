module
public import Access95
public import Main94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real Finset EnsembleY50

/-- In every admissible component of every eligible partial instance,
a colouring with at most n/500 short lists is reachable. The same
graph event controls the fraction of exceptions in each component. -/
theorem component_redraw {V : Type*} [Fintype V] {d : ℕ} {C₀ : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hl : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    0 < c₃ choiceB ∧
    uniform d (fun G : Network V => ¬component_bound d C₀ G) ≤
      420001*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  have hp := log_pos (by exact_mod_cast hd : (1:ℝ) < d)
  have hv : (0:ℝ) < Fintype.card V :=
    (mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < d) : (0:ℝ) < d) _) hp).trans_le hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hv)
  refine ⟨short_constant choice.1, le_trans ?_ (joint95 hh hd hn choice.1 hl hc)⟩
  apply prob_le
  intro G hr hbad h
  exact hbad (component_of h.1 h.2 hr hd hn hl hc)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.component_redraw
