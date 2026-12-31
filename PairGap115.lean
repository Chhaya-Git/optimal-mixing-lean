module
public import Empirical115
public import Realise115

@[expose] public section

/-! Expected numbers of assignments on a uniform pairing. Both
neighbourhoods are arbitrary. Only the two-colouring count restricts the
colour proportions, and only in each coordinate separately. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {V J A : Type} [Fintype V] [Fintype A] {d q : ℕ}

def pairMean115 (e : J × Bool ≃ V × Fin d) (s : Finset (V → A × (Fin d → A))) : ℝ :=
  (∑ σ : Equiv.Perm (V × Fin d),
    ((univ.filter fun c : V → A => decorate115 e σ c ∈ s).card:ℝ)) /
      Fintype.card (Equiv.Perm (V × Fin d))

theorem pairMean_nn115 (e : J × Bool ≃ V × Fin d) (s : Finset (V → A × (Fin d → A))) :
    0 ≤ pairMean115 e s := by unfold pairMean115; positivity

theorem pairMean_eq115 (e : J × Bool ≃ V × Fin d) (s : Finset (V → A × (Fin d → A))) :
    pairMean115 e s = ∑ f ∈ s, shuffle115 (ports115 f) (opp115 e Prod.swap) :=
  realise115 e s

theorem pair_gaps115 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {U : Set (OneData114 d q)} (hu : IsOpen U)
    (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    {W : Set (Data114 d q)} (hw : IsOpen W)
    (hp : (flat114 q,productWord114 d) ∈ W) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J] (e : J × Bool ≃ V × Fin d),
      pairMean115 e (singleSet115 V d q Uᶜ) ≤
        penalty115 q d (Fintype.card V) * exp ((Fintype.card V:ℝ)*(Draw84.rate d q-δ)) ∧
      pairMean115 e (pairedSet115 V d q {Z | Z ∉ W ∧ near114 Z.1 ε}) ≤
        penalty115 (q*q) d (Fintype.card V) * exp ((Fintype.card V:ℝ)*(2*Draw84.rate d q-δ)) := by
  have h := spare114 hq hl hb
  have hd : 0 < d := by omega
  obtain ⟨ε,δ,hε,hδ,hsing,hpair⟩ := both_gaps114 hq hl hb hs hu hc hw hp
  refine ⟨ε,δ,hε,hδ,?_⟩
  intro V J _ _ _ e
  rw [pairMean_eq115,pairMean_eq115]
  exact ⟨single_count115 e hd hsing,paired_count115 e hd (fun Z hz ho =>
    hpair Z hz ho.1 ho.2)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pairMean_nn115
#print axioms PaperB.Overlap107.pairMean_eq115
#print axioms PaperB.Overlap107.pair_gaps115
