module
public import Both93
public import Upper93
public import Large93

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real EnsembleY50 Tables92

/-- Simultaneous graph inputs to the redraw. The column constraint on
the lists and the bound on omitted neighbours are additional hypotheses
in Lists.boost and Lists.large. -/
theorem graph_inputs {V : Type*} [Fintype V] {d : ℕ} {C₀ B : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B) (hl : 10^10*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    uniform d (fun G : Network V =>
      ¬(countBoth d C₀ B G ∧ UpperX50.Upper G (log d) 1024)) ≤
      22*(d:ℝ)^3/Fintype.card V := by
  have hp := log_pos (by exact_mod_cast hd : (1:ℝ) < d)
  have hl' : 10^36 ≤ log (d:ℝ) := by
    rw [← log_le_log_iff (by positivity) hp,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), hB, hl]
  have hw (G : Network V) (h : ¬(countBoth d C₀ B G ∧ UpperX50.Upper G (log d) 1024)) :
      ¬countBoth d C₀ B G ∨ ¬UpperX50.Upper G (log d) 1024 := not_and_or.mp h
  refine (UnionH50.two d hw).trans
    ((add_le_add (counting hh hd hn hB hl hc) (upper93 hd hl' hh hn)).trans_eq ?_)
  ring

end PaperB.Redraw93
#print axioms PaperB.Redraw93.graph_inputs
