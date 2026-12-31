module
public import All105
public import Zone104

@[expose] public section

/-! One random graph event for the full palette range. The marginal
estimate is for each colour which avoids the pinned neighbours.
The mixing conclusion is still restricted to the bounded window. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}


variable {c : ℝ}
def inputs105 (G : Network V) (d N : ℕ) (c : ℝ) : Prop :=
  Inputs104 G d N (width105 c) ∧ long105 d G

def full105 (d : ℕ) (G : Network V) : Prop :=
  fibres104 d G ∧ connected104 d G ∧ marginals105 d G

theorem input_event105 (hc : 10000 ≤ c) : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ, 100000 ≤ log (log d) ∧ ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V => ¬inputs105 G d N c) ≤
      10^112*(d:ℝ)^6/Fintype.card V := by
  obtain ⟨d₁,h₁,hbase⟩ := event101_wide
  obtain ⟨d₂,_,hz⟩ := size104 (width_pos105 hc)
  refine ⟨max d₁ d₂,h₁.trans (le_max_left _ _),?_⟩
  intro d hd
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨S,hlog⟩ := hz d hb
  obtain ⟨hl,_,N,grid,hp⟩ := hbase d ha
  refine ⟨N,hlog,?_⟩
  intro V _ hm hn
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) S.giant.hl).trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl.min,exp_log (zero_lt_one.trans hd'),(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  refine (UnionH50.two d ?_).trans
    ((add_le_add (inputs_prob104 H hs hm hn S grid (hp V hm hn)) (long_prob105 H hm)).trans ?_)
  · intro G hf
    exact not_and_or.mp hf
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ H.hn.le
  linarith only [one_le_pow₀ hd'.le (n:=6),le_self_pow₀ hd'.le (by decide : 6 ≠ 0)]

theorem all_of105 (hc : 10000 ≤ c) (E : inputs105 G d N c) : full105 d G := by
  have hf := fibres_of104 E.1.prior.1 E.1.base
  exact ⟨hf,connected_of104 E.1.prior.1.2.2.2.2.1 hf,marginals_of105 E.1 E.2 hc⟩

theorem all_uniform105 : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V => ¬full105 d G) ≤
      10^112*(d:ℝ)^6/Fintype.card V := by
  obtain ⟨d₀,h₀,h⟩ := input_event105 (le_refl 10000)
  refine ⟨d₀,h₀,?_⟩
  intro d hd V _ hm hn
  obtain ⟨N,_,hp⟩ := h d hd
  refine le_trans ?_ (hp V hm hn)
  apply prob_le
  exact fun _ _ hf hg => hf (all_of105 le_rfl hg)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.input_event105
#print axioms PaperB.Redraw93.all_of105
#print axioms PaperB.Redraw93.all_uniform105
