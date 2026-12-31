module
public import Ratio134

@[expose] public section

/-! One determinant comparison suffices for the sharp second moment and isolation count. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter

def determinantBound134 (d q : ℕ) :=
  1 ≤ full125 (means125 d) (biases125 d q)^2 * pairDet134 d q

theorem Scale.upper134 {d q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r)
    (h : determinantBound134 d q) : upper130 d q (local130 d q) := by
  have hpos : 0 < ratio134 d q := div_pos H.second134_pos (pow_pos H.first134_pos _)
  have hd := H.pair_det134
  have hdet : 0 < pairDet134 d q :=
    pos_of_mul_pos_right (hd.trans_gt zero_lt_one) (sq_nonneg _)
  have hl : ratio134 d q ≤ full125 (means125 d) (biases125 d q) :=
    (sq_le_sq₀ hpos.le (exp_pos _).le).mp
      ((mul_le_mul_iff_left₀ hdet).mp (hd.trans_le h))
  intro z hz
  exact H.ratio_limit134.eventually (gt_mem_nhds (hl.trans_lt hz))

theorem many_if134 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : determinantBound134 d q) :
    ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) :=
  many_if131 hq hl hb hs ((scale_of_band hq hl rfl rfl hb).upper134 hu)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.upper134
#print axioms PaperB.Overlap107.many_if134
