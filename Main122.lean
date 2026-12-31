module
public import Lower122

@[expose] public section

/-! Both actual experiments have probability of return bounded above and below on the correct scale. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

theorem Scale.returns122 (H : Scale d q ℓ r) :
    (lower122 oneN117 (oneμ118 d q) ∧ upper119 oneN117 (oneμ118 d q)) ∧
    (lower122 twoN117 (twoμ118 d q) ∧ upper119 twoN117 (twoμ118 d q)) := by
  have hq := H.params117.1
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  exact ⟨⟨H.one_model120.lower (one_peaks118 hq hd) (one_damped119 hq hd),
        H.one_model120.upper⟩,
    ⟨H.two_model120.lower (two_peaks118 hq hd) (two_damped119 hq hd),
        H.two_model120.upper⟩⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.returns122
