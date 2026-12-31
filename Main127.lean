module
public import Main126
public import Main125
public import Loop127
public import Fiber127

@[expose] public section

/-! A concrete cycle statistic for the three remaining moment limits. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50

def ordinary127 (d : ℕ) :=
  mixed126 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d)

def planted127 (d q : ℕ) (ε : ℝ) :=
  mixed126 (evenSizes115 d) (plantedLaw126 d q ε) (counts127 d) (plantedMeans126 d q)

theorem data_of127 {d q : ℕ} {ε : ℝ} (hr : limitRatio126 d q ε)
    (hm : ordinary127 d) (hp : planted127 d q ε) : data125 d q ε :=
  data_of126 (Y := counts127 d) hr
    (Eventually.of_forall fun n σ => no_loop127 d n σ) hm hp

theorem many_if127 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hm : ordinary127 d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → limitRatio126 d q ε → planted127 d q ε →
      ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) := by
  obtain ⟨δ,hδ,h⟩ := many_if125 hq hl hb hs
  exact ⟨δ,hδ,fun ε he hε hr hp => h ε he hε (data_of127 hr hm hp)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.data_of127
#print axioms PaperB.Overlap107.many_if127
