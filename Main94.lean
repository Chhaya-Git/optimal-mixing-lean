module
public import Action94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real Finset EnsembleY50

theorem prob_le {V : Type*} [Fintype V] {d : ℕ} {P Q : Network V → Prop}
    (h : ∀ G, (∀ x, (G.nb x).card = d) → P G → Q G) :
    uniform d P ≤ uniform d Q := by
  unfold uniform
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hg
  obtain ⟨hm,hp⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hm, h G (EnsembleY50.mem.mp hm) hp⟩

/-- Section 8. Uniform simple regular graphs satisfy a simultaneous
deterministic implication from the column bound and both local tests
to the bound on the number of short lists. This theorem does not
assert the hypotheses of those tests for arbitrary assignments. -/
theorem sparse_redraw {V : Type*} [Fintype V] {d : ℕ} {C₀ : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hl : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    0 < c₃ choiceB ∧
    uniform d (fun G : Network V => ¬redraw d C₀ choiceB G) ≤
      420000*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  have hp := log_pos (by exact_mod_cast hd : (1:ℝ) < d)
  have hv : (0:ℝ) < Fintype.card V :=
    (mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < d) : (0:ℝ) < d) _) hp).trans_le hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hv)
  refine ⟨short_constant choice.1, le_trans ?_ (inputs94 hh hd hn choice.1 hl hc)⟩
  apply prob_le
  intro G hr hbad h
  exact hbad (graphReady.redraw_of h hr hd choice.1 choice.2 hl hc)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.sparse_redraw
