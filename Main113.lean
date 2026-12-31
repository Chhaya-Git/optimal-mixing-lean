module
public import Large113

@[expose] public section

/-! The pair entropy rate at exact balance. The required overlap
comparison is now proved for every Profile. No counting theorem or
local limit estimate is assumed in the proof of this inequality. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


theorem Profile.rate113 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    phi x P ≤ 2*Draw84.rate d q ∧ (phi x P = 2*Draw84.rate d q → Independent x P) :=
  D.rate109 hl hb hs (scale_of_band D.bal.large hl rfl rfl hb).covers113

theorem Profile.strict113 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) (hn : ¬ Independent x P) :
    phi x P < 2*Draw84.rate d q := by
  obtain ⟨hu,he⟩ := D.rate113 hl hb hs
  exact lt_of_le_of_ne hu (fun h => hn (he h))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.rate113
#print axioms PaperB.Overlap107.Profile.strict113
