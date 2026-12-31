module
public import Ratio132

@[expose] public section

/-! A single upper bound on two truncated quadratic expectations suffices for the exponential count. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem Scale.pass132 {d q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    upper130 d q (gaussianRatio132 d q) ↔ upper130 d q (local130 d q) := by
  refine ⟨fun h => pass_upper130 h ?_,fun h => pass_upper130 h H.ratio132⟩
  simpa only [neg_sub,neg_zero] using H.ratio132.neg

theorem many_if132 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (gaussianRatio132 d q)) :
    ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) :=
  many_if131 hq hl hb hs ((scale_of_band hq hl rfl rfl hb).pass132.mp hu)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.pass132
#print axioms PaperB.Overlap107.many_if132
