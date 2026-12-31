module
public import Window144
public import Combine144
public import Ratio144
public import Volume144
public import Price144

@[expose] public section

/-! A lower bound for the entropy coefficient in every bounded additive window, also for growing degrees. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {K : ℝ}

open ScopeH50 Filter
variable {A δ : ℝ}

def lower144 (A δ : ℝ) (d : ℕ) (G : Network V) :=
  estimates142 d G ∧ ∀ q, Q d q → log (d:ℝ) - 2*log (log (d:ℝ)) - A ≤ (d:ℝ)/q →
    total143 G q ≤ Fintype.card V * ((6+2*price144 A)*log (d:ℝ)) ∧
    ∀ K : ℝ, 0 ≤ K → tensor143 G q K →
      (1-δ)*log (d:ℝ)/log (log (d:ℝ)) ≤ K

theorem lower_of144 (D : Data (Fintype.card V) d (log d))
    (hn : 2*10^10*(d:ℝ)^2 ≤ Fintype.card V) (ha : 0 ≤ A)
    (ht : log (d:ℝ)/2 ≤ log (d:ℝ) - 2*log (log (d:ℝ)) - A - 1)
    (hδ : ∀ q : ℕ, Q d q → ∀ K : ℝ, 0 ≤ K →
      log (q:ℝ) ≤ K * log ((6+2*price144 A) * log (d:ℝ)) →
      (1-δ)*log (d:ℝ)/log (log (d:ℝ)) ≤ K)
    (hg : estimates142 d G)
    (h : AvoidH50.Good G ((log (d:ℝ)-2*log (log (d:ℝ))-A-1)*Fintype.card V/d)
      (price144 A*ScopeH50.size (Fintype.card V) d (log d))) : lower144 A δ d G := by
  refine ⟨hg,?_⟩
  intro q hq hr
  have hp : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq.1
  have hf : 0 < price144 A := by unfold price144; positivity
  have hw : 0 < ScopeH50.size (Fintype.card V) d (log d) := by linarith only [D.size_one]
  have hh := (charge144 (Nat.cast_pos.mp D.hn) (Nat.cast_pos.mp D.hd) hg hq
    (by positivity) (volume144 D ha ht hp hr h)).trans (budget144 D ht hp hr hf.le hn)
  refine ⟨hh,?_⟩
  intro K hk hk'
  exact hδ q hq K hk (mean143 (Nat.cast_pos.mp D.hn) (hg.1 q hq).1 hk hk'
    (mul_pos (by positivity) D.hℓ) hh)


theorem coefficient144 (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type) [Fintype V],
    N ≤ Fintype.card V → ∀ d : ℕ, d₀ ≤ d → Even (Fintype.card V*d) →
    (d:ℝ)^6*log d ≤ Fintype.card V →
    1-ε ≤ EnsembleY50.uniform d (lower144 A δ d (V:=V)) := by
  have hf : 1 ≤ 6 + 2*price144 A := by
    unfold price144
    linarith only [exp_pos (A+4)]
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨D,hD,hs⟩ := uniform142
  obtain ⟨d₀,h₀⟩ := eventually_atTop.1 ((eventually_ge_atTop D).and
    ((ratio144 hf hδ).and (hl.eventually (eventually_ge_atTop
      (max (10^36 : ℝ) (max (4*(A+1)) (4*price144 A)))))))
  refine ⟨d₀,hD.trans (h₀ _ le_rfl).1,?_⟩
  intro ε he
  have he' := half_pos he
  obtain ⟨N,hN⟩ := hs (ε/2) he'
  refine ⟨max N ⌈(1/(ε/2))^2⌉₊,?_⟩
  intro V _ hn d hd hm hz
  obtain ⟨hd',hr,hw⟩ := h₀ d hd
  obtain ⟨hL,hA,hF⟩ := show 10^36 ≤ log (d:ℝ) ∧ 4*(A+1) ≤ log (d:ℝ) ∧
      4*price144 A ≤ log (d:ℝ) by simpa only [Function.comp_apply,max_le_iff] using hw
  obtain ⟨H,hg⟩ := scale144 hL hz
  have ht := fit144 hL hA
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  have hh := small144 H he' ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn''))
  exact combine144 (hN V hn' d hd' hm hz)
    ((price_event144 H ha (by linarith only [hF]) ht).trans hh)
    (fun _ => lower_of144 H hg ha ht hr)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lower_of144
#print axioms PaperB.Overlap107.coefficient144
