module
public import Event104
public import Accurate104
public import Apply104
public import Marginal104

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}


/-- One graph handles the entire bounded-mean range. -/
def zoneResult104 (d : ℕ) (K : ℝ) (G : Network V) : Prop :=
  fibres104 d G ∧ connected104 d G ∧ marginals104 d K G ∧
    ∀ q, zone104 (Fintype.card V) d q K →
      ∀ [Nonempty (Fin q)], G.accurate103 (Fin q) d (log d)

theorem result104 (E : Inputs104 G d N K) (hlog : 100000 ≤ log (log d)) :
    zoneResult104 d K G := by
  have hf := fibres_of104 E.prior.1 E.base
  exact ⟨hf,connected_of104 E.prior.1.2.2.2.2.1 hf,marginals_of104 E,
    fun _ hq _ => accurate104 E hq (fast104 E hq hlog)⟩

theorem zone_mixing104 (hK : 1 ≤ K) : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V => ¬zoneResult104 d K G) ≤
      10^111*(d:ℝ)^6/Fintype.card V := by
  obtain ⟨d₁,h₁,hbase⟩ := event101_wide
  obtain ⟨d₂,_,hz⟩ := size104 hK
  refine ⟨max d₁ d₂,h₁.trans (le_max_left _ _),?_⟩
  intro d hd V _ hm hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨S,hlog⟩ := hz d hb
  obtain ⟨hl,_,N,grid,hp⟩ := hbase d ha
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) S.giant.hl).trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl.min,exp_log (zero_lt_one.trans hd'),(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  refine le_trans ?_ (inputs_prob104 H hs hm hn S grid (hp V hm hn))
  apply prob_le
  exact fun _ _ hf hg => hf (result104 hg hlog)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.result104
#print axioms PaperB.Redraw93.zone_mixing104
