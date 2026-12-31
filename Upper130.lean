module
public import Tilt130
public import Below130

@[expose] public section

/-! It suffices to control the upper limit of the moment ratio and the disjoint part of the planted moments. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q k : ℕ} {ε : ℝ}

def upper130 (d q : ℕ) (u : ℕ → ℝ) :=
  ∀ b : ℝ, full125 (means125 d) (biases125 d q) < b →
    ∀ᶠ n in evenSizes115 d, u n < b

def directed130 (d q : ℕ) (ε : ℝ) :=
  disjoint_law130 d (plantedLaw126 d q ε) (plantedMeans126 d q)

theorem upper_bounded130 (hu : upper130 d q (ratio126 d q ε)) :
    bounded130 d (normalized125 d q ε) := by
  let M := full125 (means125 d) (biases125 d q)
  refine ⟨M+1,?_⟩
  filter_upwards [hu (M+1) (by change M < M+1; linarith)] with n hn
  rw [exact_ratio126]
  exact hn.le

theorem sharp130 {ℓ r : ℝ} (H : Scale d q ℓ r) (hd : 0 < d)
    (hu : upper130 d q (ratio126 d q ε)) (ht : directed130 d q ε) :
    data125 d q ε := by
  have hm : planted127 d q ε :=
    reduce130 hd (normalized125 d q ε) (upper_bounded130 hu) ht
  have hp : ∀ n σ, 0 ≤ pairLaw125 d n σ := fun _ => (uniform_law125 _).nn
  have ho : ordinary125 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d) :=
    ordinary_of126 (Eventually.of_forall hp) (ordinary129 hd)
  have hw : weighted125 (evenSizes115 d) (pairLaw125 d) (normalized125 d q ε)
      (counts127 d) (means125 d) (biases125 d q) :=
    weighted_of126 (Eventually.of_forall hp)
      (Eventually.of_forall (normalized_nn126 d q ε)) hm
  refine data_of129 hd (tendsto_order.mpr ⟨?_,hu⟩) hm
  intro b hb
  simpa only [exact_ratio126] using below130 hp H.square125 ho hw hb

end PaperB.Overlap107
#print axioms PaperB.Overlap107.upper_bounded130
#print axioms PaperB.Overlap107.sharp130
