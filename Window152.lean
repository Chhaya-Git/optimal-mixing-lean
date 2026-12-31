module
public import Empty152

@[expose] public section

/-! Within the specified band, except possibly at the one undecided integer, feasibility, existence of isolated states and total variation behaviour hold simultaneously without the smaller-palette theorem. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def stuck152 (G : Network (Fin n)) (q : ℕ) : Prop :=
  ∃ x : G.State (Fin q), ∃ S : Finset (G.State (Fin q)), ∀ k : ℕ,
    1 - 1 / (q.factorial:ℝ) ≤ G.heat^[k] (flag139 S) x - ∑ t ∈ S, G.uniform t

def decided152 (G : Network (Fin n)) (d a b q : ℕ) : Prop :=
  feasible140 G q ∧ (Y115 q G ≠ 0 ↔ q ≤ a) ∧ (linked140 G q ↔ b ≤ q) ∧
    (q ≤ a → components140 G q ∧ stuck152 G q) ∧ (b ≤ q → optimum151 G d q)

def joint152 (A δ γ : ℝ) (d a b n : ℕ) (G : Network (Fin n)) :=
  paper147 A δ γ d a b n G ∧ fast151 A δ n d G ∧ empty152 d n G ∧
  (∀ q ≥ b, optimum151 G d q) ∧
  (∀ q, band140 d q → (a < q ∧ q < b) ∨ decided152 G d a b q)

theorem window152 {G : Network (Fin n)} (hn : 0 < n) (hl : 10^36 ≤ log (d:ℝ))
    (e : endpoints140 d a b) (h : paper147 A δ γ d a b n G)
    (he : empty152 d n G) (hu : ∀ q ≥ b, optimum151 G d q) (hq : band140 d q) :
    (a < q ∧ q < b) ∨ decided152 G d a b q := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hg := e.gap
  by_cases hlq : q ≤ a
  · have hi := h.2.1 q (e.pos q hq hlq)
    have hc := h.2.2.1.2.1 q hlq hq
    have hs := trapped150 hq.1 hc
    obtain ⟨s,_⟩ := hs
    exact Or.inr ⟨⟨s⟩,iff_of_true hi.1 hlq,iff_of_false hi.2.2.1 (by omega),
      fun _ => ⟨hc,trapped150 hq.1 hc⟩,fun _ => by omega⟩
  rcases lt_or_ge q b with hb|hb
  · exact Or.inl ⟨by omega,hb⟩
  have hm := h.2.2.1.2.2 q hb
  exact Or.inr ⟨hm.1,iff_of_false (fun hne => hne (above152 hl e he hq hb)) hlq,
    iff_of_true hm.2.1 hb,fun _ => by contradiction,hu q⟩

theorem intersection152 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d (joint152 A δ γ d a b) := by
  filter_upwards [fixed151 ha hδ,eventually_gt_atTop 0,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d hh hd hl
  obtain ⟨a,b,e,h⟩ := hh
  refine ⟨a,b,e,fun γ hγ => (attach152 hd (h γ hγ)).regular ?_⟩
  rintro n hn G _ ⟨⟨hp,hf,hu⟩,he⟩
  exact ⟨hp,hf,he,hu,fun _ => window152 hn hl e hp he hu⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.window152
#print axioms PaperB.Overlap107.intersection152
