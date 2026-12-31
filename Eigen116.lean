module
public import EigenClass116

@[expose] public section

/-! In the transition band each eigenvalue of the mean-zero
operator satisfies the quantitative summability bound. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1300000
variable {d q : ℕ} {ℓ r : ℝ} {z : ℂ} {f : Fin q → Fin q → ℂ}

theorem Scale.eigen116 (H : Scale d q ℓ r)
    (hz : (∑ i, row116 f i) = 0)
    (hf : ∃ i j, i ≠ j ∧ f i j ≠ 0)
    (he : ∀ i j, i ≠ j → step116 (theta116 d (q-1)) f i j = z*f i j) :
    (d:ℝ)*(|theta116 d (q-1)|+‖z‖^2) ≤ 124*ℓ^2/q ∧ 124*ℓ^2/q < 1/8 := by
  have hq : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith only [H.many])
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
  have ht : |theta116 d (q-1)| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) hd).trans
      ((H.theta116_small.1.trans H.theta116_small.2).trans (by norm_num))
  exact H.square116 (eigen_norm116 hq ht hz hf he)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.eigen116
