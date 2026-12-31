module
public import Stage98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

open EnsembleY50

/-- Retain the graph estimates needed when we later switch to batches. -/
def ready98 [Fintype V] (d : ℕ) (C₀ : ℝ) (G : Network V) :=
  stage98 d C₀ G ∧ SparseM50.small 4 (1/(d:ℝ)^3) G ∧
    graphReady d C₀ choiceB G ∧ ObserveU50.Classes G (log d) ∧ Centred45.residual G d

/-- Section 9, one step before the switch to the batch regime.
The same event works for all allowed starting states, colours and
compatible independent target classes in the indicated range. -/
theorem section9_stage {C₀ : ℝ} (hc₀ : 0 ≤ C₀) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (V : Type*) [Fintype V],
      Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
      uniform d (fun G : Network V => ¬ ready98 d C₀ G) ≤
        420013*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  obtain ⟨c₀,hc',d₁,hd₁,hbase⟩ := section9_targets hc₀
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc' zero_lt_one
  let L := max (max (10^36) (exp (4*C₀))) (max (4096/c) (exp (128/(c/64))))
  refine ⟨max d₁ ⌈exp L⌉₊,hd₁.trans (le_max_left _ _),?_⟩
  intro d hd₀ V _ hm hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd₀
  have hd : 1 < d := by omega
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hdpos := zero_lt_one.trans hd'
  have hge : L ≤ log (d:ℝ) := (le_log_iff_exp_le hdpos).mpr
    ((Nat.le_ceil (exp L)).trans (Nat.cast_le.mpr h₂))
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hge
  obtain ⟨hl,hC'⟩ := max_le_iff.mp h₃
  obtain ⟨hh,he⟩ := max_le_iff.mp h₄
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hC := (le_log_iff_exp_le (zero_lt_one.trans_le hl')).mpr hC'
  have hbig : 4096 ≤ c*log d := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hh
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hl').trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl,exp_log hdpos,(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hthin := thin98_union H (show 0 < c/64 by positivity) he
  have hfail := add_le_add (hbase d h₁ V hm hn) hthin
  have htotal : uniform d (fun G : Network V =>
      ¬ (ready97 d C₀ c₀ G ∧ thin98 d (log d) (c/64) G)) ≤
      420013*(d:ℝ)^5*(log d)^2/Fintype.card V := by
    refine le_trans (UnionH50.two d ?_) (hfail.trans ?_)
    · intro G hg
      exact not_and_or.mp hg
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ H.hn.le
    have hp : (d:ℝ)^3 ≤ (d:ℝ)^5*(log d)^2 :=
      (pow_le_pow_right₀ hd'.le (by decide : 3 ≤ 5)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl'))
    linarith only [hp]
  refine le_trans ?_ htotal
  apply prob_le
  intro G hr hbad hg
  exact hbad ⟨stage98_of hr hd hl hC hc₀ hc (min_le_right _ _) (min_le_left _ _)
    hbig hg.1 hg.2,hg.2.1,hg.1.2⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.section9_stage
