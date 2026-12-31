module
public import Target97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real Finset EnsembleY50

/-- A useful event for the subsequent clearing proof. The graph
estimates remain available on the same event as the two targets. -/
def ready97 {V : Type*} [Fintype V] (d : ℕ) (C₀ c : ℝ) (G : Network V) :=
  target97 d C₀ c G ∧ graphReady d C₀ choiceB G ∧
    ObserveU50.Classes G (log d) ∧ Centred45.residual G d

/-- Both Section 9 targets for a uniform simple regular graph.
The same cutoff works at all sufficiently large degrees and is chosen
before the vertex set, palette, assignment and distinguished colour. -/
theorem section9_targets {C₀ : ℝ} (hc₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (V : Type*) [Fintype V],
      Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
      uniform d (fun G : Network V => ¬ ready97 d C₀ c G) ≤
        420010*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  obtain ⟨c,hc,L,hL⟩ := constants97 C₀
  refine ⟨c,hc,max 2 ⌈exp L⌉₊,le_max_left _ _,?_⟩
  intro d hd₀ V _ hm hn
  have hd : 1 < d := by omega
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hge : L ≤ log (d:ℝ) := (le_log_iff_exp_le hd').mpr
    ((Nat.le_ceil (exp L)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hd₀)))
  obtain ⟨hl,hbig,hc',hsize,D,hD,hcost,hlog,hD',P,hlast,hv,ha,hN⟩ := hL (log d) hge
  have hℓ : 0 < log (d:ℝ) := by linarith only [hl]
  have hn' : (0:ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn')
  refine le_trans ?_ (joint97 hd hbig hc' hm hn hl hsize hD hcost hlog P hv ha hN)
  apply prob_le
  intro G hr hbad hg
  exact hbad ⟨hg.targets hr hd hn hbig hc' hc₀ hl hsize hv hD' hlast,
    hg.1.1,hg.1.2,hg.2.1⟩

end PaperB.Redraw93
#print axioms PaperB.Redraw93.section9_targets
