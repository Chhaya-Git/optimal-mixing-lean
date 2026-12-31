module
public import LogDet135
public import Decay135

@[expose] public section

/-! A convergent trace series identifies the exact second moment limit without a spectral hypothesis. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ} {ℓ r : ℝ}

theorem Scale.cycle_det135 (H : Scale d q ℓ r) :
    full125 (means125 d) (biases125 d q)^2 * pairDet134 d q = 1 := by
  have hq := H.params134.1
  rw [← pair_value135 d q (by omega)]
  exact logdet135 H.interaction_decay135

theorem Scale.exact135 (H : Scale d q ℓ r) :
    ratio134 d q = full125 (means125 d) (biases125 d q) := by
  have hpos : 0 < ratio134 d q := div_pos H.second134_pos (pow_pos H.first134_pos _)
  have hd := H.pair_det134
  have hdet : 0 < pairDet134 d q :=
    pos_of_mul_pos_right (hd.trans_gt zero_lt_one) (sq_nonneg _)
  have he := mul_right_cancel₀ hdet.ne' (hd.trans H.cycle_det135.symm)
  exact (sq_eq_sq₀ hpos.le (show 0 ≤ full125 (means125 d) (biases125 d q) from
    (exp_pos _).le)).mp he

theorem Scale.sharp135 (H : Scale d q ℓ r) :
    Tendsto (local130 d q) (evenSizes115 d) (nhds (full125 (means125 d) (biases125 d q))) :=
  H.exact135 ▸ H.ratio_limit134

theorem Scale.upper135 (H : Scale d q ℓ r) :
    upper130 d q (local130 d q) := H.upper134 H.cycle_det135.ge

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.cycle_det135
#print axioms PaperB.Overlap107.Scale.exact135
#print axioms PaperB.Overlap107.Scale.sharp135
#print axioms PaperB.Overlap107.Scale.upper135
