module
public import Zone104

@[expose] public section

/-! A fixed additive interval can extend arbitrarily far below L in the
ratio d/q. The starting degree depends on the interval. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Penalty87
variable {w : ℝ}

def rapid104 (d : ℕ) (w : ℝ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  fibres104 d G ∧ connected104 d G ∧
    ∀ q, palette104 d q → ℓ-2*log ℓ-w ≤ (d:ℝ)/q →
      ∀ [Nonempty (Fin q)], G.accurate103 (Fin q) d ℓ

theorem joint_mixing104 (hw : 0 ≤ w) : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V => ¬rapid104 d w G) ≤
      10^112*(d:ℝ)^6/Fintype.card V := by
  obtain ⟨d₁,h₁,hoff⟩ := zone_mixing104 (by linarith only [one_le_exp hw] : 1 ≤ 2*exp w)
  obtain ⟨d₂,_,hon⟩ := transition_mixing103
  obtain ⟨d₃,_,hl⟩ := large101_wide
  refine ⟨max d₁ (max d₂ (max d₃ ⌈exp (4*w)⌉₊)),h₁.trans (le_max_left _ _),?_⟩
  intro d hd V _ hm hn
  obtain ⟨ha,hr⟩ := max_le_iff.mp hd
  obtain ⟨hb,hr'⟩ := max_le_iff.mp hr
  obtain ⟨hc,he⟩ := max_le_iff.mp hr'
  have hp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlg := (hl d hc).min
  have h4 : 4*w ≤ log (d:ℝ) := (le_log_iff_exp_le (zero_lt_one.trans hp)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr he))
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hlg] : 1 ≤ log (d:ℝ))).trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hlg,exp_log (zero_lt_one.trans hp),(pow_le_pow_right₀ hp.le (by decide : 2 ≤ 6)).trans hs⟩
  refine (UnionH50.two d ?_).trans ((add_le_add (hoff d ha V hm hn) (hon d hb V hm hn)).trans ?_)
  · intro G hf
    by_cases hg : zoneResult104 d (2*exp w) G
    · right
      intro ht
      apply hf
      refine ⟨hg.1,hg.2.1,?_⟩
      intro q hq low _
      rcases hq.2.2 with hu|hb'
      · obtain ⟨hr,hlo,_,hm⟩ := window104 H hs hw h4 hq.1 low hu
        exact hg.2.2.2 q ⟨hr,hlo,hm⟩
      exact (ht q hb').1
    exact Or.inl hg
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ H.hn.le
  linarith only [show 0 ≤ (d:ℝ)^6 by positivity]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.joint_mixing104
