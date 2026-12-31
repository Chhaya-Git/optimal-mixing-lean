module
public import Moment126

@[expose] public section

/-! The three remaining limits may be supplied as a raw moment ratio and mixed factorial moments for the two laws. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q n : ℕ} {ε : ℝ} {Y : ∀ n, space125 d n → ℕ → ℕ}


def limitRatio126 (d q : ℕ) (ε : ℝ) :=
  Tendsto (ratio126 d q ε) (evenSizes115 d) (nhds (full125 (means125 d) (biases125 d q)))

def plantedLaw126 (d q : ℕ) (ε : ℝ) := shifted126 (pairLaw125 d) (normalized125 d q ε)

def plantedMeans126 (d q : ℕ) := meanShift126 (means125 d) (biases125 d q)

theorem data_of126
    (hr : limitRatio126 d q ε)
    (hz : ∀ᶠ n in evenSizes115 d, ∀ w, simple125 d n w → Y n w 0 = 0)
    (hm : mixed126 (evenSizes115 d) (pairLaw125 d) Y (means125 d))
    (hp : mixed126 (evenSizes115 d) (plantedLaw126 d q ε) Y (plantedMeans126 d q)) :
    data125 d q ε := by
  have h : ∀ᶠ n in evenSizes115 d, ∀ w, 0 ≤ pairLaw125 d n w :=
    Eventually.of_forall fun _ => (uniform_law125 _).nn
  refine ⟨?_,Y,hz,ordinary_of126 h hm,weighted_of126 h
    (Eventually.of_forall (normalized_nn126 d q ε)) hp⟩
  simp only [exact_ratio126]
  exact hr

end PaperB.Overlap107
#print axioms PaperB.Overlap107.data_of126
