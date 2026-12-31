module
public import Fibre99

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

open EnsembleY50

/-- The graph statement of Proposition (a) for all eligible palettes at
once. W = Uᶜ is the prescribed set, and the hypotheses permit any two
proper extensions that agree on it. -/
def fibres99 [Fintype V] (d : ℕ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, eligible d ℓ q → Nonempty (G.State (Fin q)) ∧
    ∀ α : ℝ, 0 < α → α ≤ 1/2000 →
    ∀ U : Finset V, sparseClosed G.nb ⌊α*ℓ⌋₊ Uᶜ →
      (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10) →
      ∀ s t : G.State (Fin q), G.pin U s = G.pin U t →
        ReflTransGen (G.move U) s t

theorem fibres99_of [Fintype V] (hg : ready99 d G) : fibres99 d G := by
  intro q hq
  refine ⟨exists99 hg hq,?_⟩
  intro α ha hb U hc hw s t he
  exact connect99 hg (by simpa using hq) hc
    (closed_cutoff99 hg.2.2.2.2.1.min ha.le hb) hw s t he

/-- The finite exceptional probability includes the cost of all inputs,
including existence of a common target and the two-round estimate. -/
theorem proposition_a99 : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ (d : ℕ), d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    uniform d (fun G : Network V => ¬ fibres99 d G) ≤
      420015*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  obtain ⟨d₀,hd,h⟩ := event99
  refine ⟨d₀,hd,?_⟩
  intro d hd' V hv hm hn
  refine le_trans ?_ (h d hd' V hm hn)
  apply prob_le
  exact fun _ _ hf hg => hf (fibres99_of hg)

end PaperB.Clear97
#print axioms PaperB.Clear97.fibres99_of
#print axioms PaperB.Clear97.proposition_a99
