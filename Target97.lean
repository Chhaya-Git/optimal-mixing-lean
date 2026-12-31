module
public import Connect97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87 PlanE50
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → Option C} {G : Network V} {A : V → Finset (Option C)}
    {Z : Finset V} {m u : ℝ} {x y w : V} {k : ℕ} {o : C}

/-- For each eligible palette, each permitted number of deletions,
every admissible start, and each fixed colour, there is one reachable
state satisfying both short-list bounds. Marked sites include Z. -/
def target97 (d : ℕ) (C₀ c : ℝ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, Penalty87.eligible d ℓ q →
    ∀ j : ℕ, j < deletionLimit q →
    ∀ (s : V → Option (Fin (q-j))) (Z : Finset V) (A : V → Finset (Option (Fin (q-j)))),
      Admissible G none A s →
      (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10) →
      (∀ x ∉ Z, A x = univ) →
      let t := 1-fractionOf (exterior s none)
      1-C₀/ℓ ≤ t → t ≤ 1-(j:ℝ)/deletionLimit q →
      ∀ i : Option (Fin (q-j)), ∃ z, Reach G none A s z ∧
        ((marked G none A Z (c*ℓ) z).card:ℝ) ≤ Fintype.card V/ℓ^16 ∧
        (((marked G none A Z (c*ℓ) z).filter fun x => z x = i).card:ℝ) ≤
          Fintype.card V/((d:ℝ)*ℓ^4)

theorem Good97.targets [Nonempty V] {d : ℕ} {C₀ D c : ℝ}
    {P : Ladder96 (log d) (2+4*C₀)}
    (hg : Good97 d C₀ P G) (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) (hc' : 0 ≤ C₀)
    (hl : 10^36 ≤ log (d:ℝ)) (hsize : 4 ≤ c₃ choiceB*log d)
    (hv : P.v = D/log d) (hD : 1/c₃ choiceB ≤ D)
    (hlast : P.last = c*log d) : target97 d C₀ c G := by
  intro q hq j hj s Z A hs hz ha t ht ht' i
  rw [← hlast]
  refine conditional_target hr hd hn hbig hc hc' hg.1.1 hg.1.2 hg.2.1 hq hj
    s Z A hs hz ha ht ht' P ?_ i
  intro w hw
  have hp := eligible97 hd hl hc hc' hq hj ht ht'
  exact hg.small hd hl hsize hv hD hp (w.property.valid hs) ha hw

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Good97.targets
