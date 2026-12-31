module
public import MissingScale112
public import Single112

@[expose] public section

/-! Both singleton bounds follow from deleting requirements. No other
hypotheses on the coverage probabilities remain in the initial slope. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {I J : Finset (Fin q)} {p : Fin q → ℝ} {ℓ r : ℝ}

theorem Scale.ratio_control112 (H : Scale (d+1) q ℓ r) (hp : Law p) {a : Fin q}
    (hsub : I ⊆ univ.erase a)
    (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q)
    (hb : ∀ i ≠ a, i ∉ I → tol q ≤ |((q:ℝ)-1)*p i-1|) :
    RatioControl111 d p a I ((q:ℝ)-1) (tol q) (lineFactor111 q ℓ) (lineFactor111 q ℓ) :=
  ⟨hsub,fun i hi => (hg i hi).trans H.tol_bounds.2.1,hb,
    H.singleton_small112 hp hg,H.singleton_diff112 hp hg⟩

theorem Scale.initial_slope112 (H : Scale (d+1) q ℓ r) {t : Cell q → ℝ} (ht : Law t)
    {s : Cell q} (hs : ∀ b, 0 < t b → compat s b)
    (hi : I ⊆ univ.erase s.1) (hj : J ⊆ univ.erase s.2)
    (hr : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hc : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hbr : ∀ i ≠ s.1, i ∉ I → tol q ≤ |((q:ℝ)-1)*lineRow t i-1|)
    (hbc : ∀ j ≠ s.2, j ∉ J → tol q ≤ |((q:ℝ)-1)*lineCol t j-1|) :
    |subsetSlope111 (d+1) I J t 0| ≤ tol q / 100 * Mzero s t := by
  have hf : 0 ≤ lineFactor111 q ℓ := by unfold lineFactor111; positivity
  exact initial_scale111 H ht hs hf hf le_rfl le_rfl
    (H.ratio_control112 (lineRow_law ht) hi hr hbr)
    (H.ratio_control112 (col_law111 ht) hj hc hbc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.ratio_control112
#print axioms PaperB.Overlap107.Scale.initial_slope112
