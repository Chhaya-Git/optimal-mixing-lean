module
public import Accurate106

@[expose] public section

/-! Common event on both branches of (Q), with no restriction on the
distance from the transition beyond (Q). -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}


def rapid106 (d : ℕ) (G : Network V) : Prop :=
  full105 d G ∧ ∀ q, palette104 d q →
    ∀ [Nonempty (Fin q)], G.accurate103 (Fin q) d (log d)

theorem assemble106 {κ : ℝ} (hκ : 10^48 ≤ κ) (E : inputs105 G d N κ)
    (hlog : 100000 ≤ log (log d)) (ht : rapid103 d G) : rapid106 d G := by
  refine ⟨all_of105 (by linarith only [hκ]) E,?_⟩
  intro q hq _
  rcases hq with ⟨hl,hu,ho|he⟩
  · have H : RangeF50.Range (Fintype.card V) d q (log d) :=
      ⟨E.1.prior.1.2.2.2.2.1,E.1.prior.1.2.2.2.2.2,by omega,hu,ho⟩
    by_cases hz : zone104 (Fintype.card V) d q (width105 κ)
    · exact accurate104 E.1 hz (fast104 E.1 hz hlog)
    exact accurate_high106 E hκ H hz hlog
  exact (ht q he).1

theorem joint_mixing106 : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V => ¬rapid106 d G) ≤
      10^113*(d:ℝ)^6/Fintype.card V := by
  obtain ⟨d₁,h₁,hoff⟩ := input_event105 (by norm_num : (10000:ℝ) ≤ 10^48)
  obtain ⟨d₂,_,hon⟩ := transition_mixing103
  refine ⟨max d₁ d₂,h₁.trans (le_max_left _ _),?_⟩
  intro d hd V _ hm hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨N,hlog,hp⟩ := hoff d ha
  refine (UnionH50.two d ?_).trans ((add_le_add (hp V hm hn) (hon d hb V hm hn)).trans ?_)
  · intro G hf
    by_cases hg : inputs105 G d N (10^48)
    · exact Or.inr fun ht => hf (assemble106 le_rfl hg hlog ht)
    exact Or.inl hg
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [show 0 ≤ (d:ℝ)^6 by positivity]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.assemble106
#print axioms PaperB.Redraw93.joint_mixing106
