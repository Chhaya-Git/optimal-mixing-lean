module
public import Main147
public import Law138

@[expose] public section

/-! A negligible normalised first moment gives an exponentially scaled
upper bound simultaneously on all the assignments satisfying the test. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 1400000

def number148 {q : ℕ} (P : ∀ n, Network (Fin n) → (Fin n → Fin q) → Prop)
    (n : ℕ) (G : Network (Fin n)) : ℝ := (univ.filter (P n G)).card

theorem markov148 {d q : ℕ} (P : ∀ n, Network (Fin n) → (Fin n → Fin q) → Prop)
    {r : ℝ} (hd : 0 < d)
    (h : Tendsto (fun n : ℕ => exp (-(n:ℝ)*r) * graphMean115 d (P n))
      (evenSizes115 d) (nhds 0)) :
    likely137 d (fun n G => number148 P n G < exp ((n:ℝ)*r)) := by
  let bad (n : ℕ) (G : Network (Fin n)) := exp ((n:ℝ)*r) ≤ number148 P n G
  have hb : Tendsto (fun n => uniform d (bad n)) (evenSizes115 d) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => uniform_nn115 d (bad n)) (fun n => ?_)
    have hw := markov115 d (P n) (exp ((n:ℝ)*r))
    have ht := mul_le_mul_of_nonneg_left hw (exp_pos (-(n:ℝ)*r)).le
    rw [←mul_assoc,←exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul] at ht
    rw [neg_mul]
    refine (umono135 d ?_).trans ht
    intro G hg
    refine le_trans hg (Nat.cast_le.mpr (card_le_card ?_))
    intro c hc
    exact mem_filter.mpr ⟨@mem_univ _ (@Pi.instFintype (Fin n) (fun _ => Fin q) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype n) (fun _ => Fin.fintype q)) c,(mem_filter.mp hc).2⟩
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [graphs_exist138 hd] with n hn
  simp only [←complement135 d _ hn,bad,not_le]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.markov148
