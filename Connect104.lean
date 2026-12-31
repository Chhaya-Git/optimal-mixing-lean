module
public import Base104
public import Paths104

@[expose] public section

/-! The same graph supports every palette in (Q), including q>d. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Flags.Secant.Adaptive Relation Penalty87
def palette104 (d q : ℕ) : Prop :=
  2 ≤ q ∧ q ≤ 2*d ∧
    ((d:ℝ)/q ≤ RangeF50.limit (log d) ∨ eligible d (log d) q)

def fibres104 (d : ℕ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, palette104 d q → Nonempty (G.State (Fin q)) ∧
    ∀ α : ℝ, 0 < α → α ≤ 1/2000 →
    ∀ U : Finset V, sparseClosed G.nb ⌊α*ℓ⌋₊ Uᶜ →
      (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10) →
      ∀ s t : G.State (Fin q), G.pin U s = G.pin U t →
        ReflTransGen (G.move U) s t

def connected104 (d : ℕ) (G : Network V) : Prop :=
  ∀ q, palette104 d q → Nonempty (G.State (Fin q)) ∧
    ∀ s t : G.State (Fin q), ReflTransGen (G.move univ) s t

theorem fibres_of104 (hg : ready99 d G) (hb : base104 d G) : fibres104 d G := by
  intro q hq
  rcases hq with ⟨hq,hu,ho|he⟩
  · have H : RangeF50.Range (Fintype.card V) d q (log d) :=
      ⟨hg.2.2.2.2.1,hg.2.2.2.2.2,by omega,hu,ho⟩
    refine ⟨exists104 hg H,?_⟩
    intro α ha hα U hc hw s t hp
    exact connect104 hg H (hb q H).1 hc (closed_cutoff99 H.data.min ha.le hα) hw s t hp
  exact fibres99_of hg q he

theorem connected_of104 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hf : fibres104 d G) : connected104 d G := by
  intro q hq
  refine ⟨(hf q hq).1,fun s t => (hf q hq).2 (1/2000) (by norm_num) le_rfl univ ?_ ?_ s t ?_⟩
  · intro y _
    rw [compl_univ,inter_empty,card_empty]
    exact Nat.floor_pos.mpr (by linarith only [H.min])
  · simp only [compl_univ,card_empty,Nat.cast_zero]
    positivity
  · funext x; simp [Network.pin]

theorem paths_all104 : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V =>
      ¬(fibres104 d G ∧ connected104 d G)) ≤ 420019*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  obtain ⟨d₁,h₁,hbase⟩ := event99
  refine ⟨max d₁ ⌈exp (10^36)⌉₊,h₁.trans (le_max_left _ _),?_⟩
  intro d hd V _ hm hn
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hpos := zero_lt_one.trans hd'
  have hl : 10^36 ≤ log (d:ℝ) := (le_log_iff_exp_le hpos).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd₂))
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hl').trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl,exp_log hpos,(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩

  refine (UnionH50.two d ?_).trans ((add_le_add (hbase d hd₁ V hm hn) (base_prob104 H hm)).trans ?_)
  · intro G hf
    by_cases hg : ready99 d G
    · right
      exact ⟨hg.1.2.2.2.2, fun hx => hf ⟨fibres_of104 hg hx,connected_of104 H (fibres_of104 hg hx)⟩⟩
    exact Or.inl hg
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ H.hn.le
  have hpow : (d:ℝ) ≤ (d:ℝ)^5*(log d)^2 :=
    (le_self_pow₀ hd'.le (by decide : 5 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl'))
  linarith only [hpow]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.fibres_of104
#print axioms PaperB.Redraw93.connected_of104
#print axioms PaperB.Redraw93.paths_all104
