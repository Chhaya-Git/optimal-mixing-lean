module
public import Below131

@[expose] public section

/-! The lower tails of the full isolated count reduce to one sharp upper bound on the ratio of central sums. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem data_of131 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε := by
  obtain ⟨δ₁,h₁,h⟩ := directed131 hq hl hb hs
  obtain ⟨δ₂,h₂,h'⟩ := local_ratio130 hq hl hb hs
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,?_⟩
  intro ε he hε
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hε
  have H := scale_of_band hq hl rfl rfl hb
  exact sharp130 H H.params117.2.2.1 (pass_upper130 hu (h' ε he he₂)) (h ε he he₁)

theorem small_if131 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∀ η : ℝ, 0 < η → ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in evenSizes115 d,
      EnsembleY50.uniform d (fun G : Network (Fin n) =>
        exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ z) < η := by
  obtain ⟨δ,hδ,h⟩ := small_count125 hq hl hb hs
  obtain ⟨b,hb',hf⟩ := data_of131 hq hl hb hs hu
  have hp := lt_min hδ hb'
  exact h _ hp (min_le_left _ _) (hf _ hp (min_le_right _ _))

theorem many_if131 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) := by
  obtain ⟨δ,hδ,h⟩ := many_if125 hq hl hb hs
  obtain ⟨b,hb',hf⟩ := data_of131 hq hl hb hs hu
  have hp := lt_min hδ hb'
  exact h _ hp (min_le_left _ _) (hf _ hp (min_le_right _ _))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.data_of131
#print axioms PaperB.Overlap107.small_if131
#print axioms PaperB.Overlap107.many_if131
