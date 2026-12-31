module
public import Limit133

@[expose] public section

/-! Recover a limit of factorial moments from limits on bounded continuous tests. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter

def testLimit133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) (a : ℝ) :=
  ∃ b : ℝ → ℝ, Tendsto b atTop (nhds a) ∧ ∀ᶠ L : ℝ in atTop,
    Tendsto (fun n => sample133 (Fin n) N M μ (test133 L)) (evenSizes115 d) (nhds (b L))

theorem Model120.transfer133 (H : Model120 N F D M μ) {a : ℝ}
    (ha : testLimit133 N M μ a) :
    Tendsto (fun n => localMean118 (Fin n) (Fin (n*d/2)) N M μ)
      (evenSizes115 d) (nhds a) := by
  obtain ⟨b,hb,ht⟩ := ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨L,hL,h₁,h₂⟩ := (ht.and ((Metric.tendsto_nhds.mp hb _ he).and (H.approx133 he))).exists
  filter_upwards [Metric.tendsto_nhds.mp hL _ he,h₂] with n hn h
  rw [←Real.dist_eq] at h
  refine lt_of_le_of_lt (dist_triangle _ (sample133 (Fin n) N M μ (test133 L)) _) ?_
  have hu := dist_triangle (sample133 (Fin n) N M μ (test133 L)) (b L) a
  linarith only [hn,hu,h,h₁]

theorem Scale.from_tests133 {d q : ℕ} {ℓ r a b : ℝ} (H : Scale d q ℓ r)
    (ha : testLimit133 oneN117 (mOne117 q) (oneμ118 d q) a)
    (hb : testLimit133 twoN117 (mTwo117 q) (twoμ118 d q) b)
    (hp : 0 < a) (hu : b/a^2 ≤ full125 (means125 d) (biases125 d q)) :
    upper130 d q (local130 d q) := by
  have h : Tendsto (local130 d q) (evenSizes115 d) (nhds (b/a^2)) :=
    (H.two_model120.transfer133 hb).div ((H.one_model120.transfer133 ha).pow 2) (by positivity)
  intro z hz
  exact h.eventually (gt_mem_nhds (hu.trans_lt hz))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.transfer133
#print axioms PaperB.Overlap107.Scale.from_tests133
