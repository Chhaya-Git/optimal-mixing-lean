module
public import Precision141

@[expose] public section

/-! Two integer palettes at the opposite ends of the refined rate bracket. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000
variable {d : ℕ}

theorem small_shift141 {ℓ x : ℝ} (hl : 10^36 ≤ ℓ)
    (hx : |x - 2*(log ℓ/ℓ)| ≤ 4000*(log ℓ/ℓ)^2) :
    |x| ≤ 3*(log ℓ/ℓ) ∧ |x| ≤ 1/10 := by
  let u := log ℓ/ℓ
  have hp : 0 < ℓ := by linarith only [hl]
  have hu : 0 ≤ u := div_nonneg (log_nonneg (by linarith only [hl])) hp.le
  have hs : u ≤ 1/10000 := by
    rw [show u = log ℓ/ℓ from rfl,div_le_iff₀ hp]
    linarith only [log_small141 hl,hl]
  have he : 4000*u^2 ≤ u := by
    linarith only [hu,mul_le_mul_of_nonneg_right hs hu]
  change |x-2*u| ≤ 4000*u^2 at hx
  have hb : |x| ≤ 3*u := abs_le.mpr
    ⟨by linarith only [(abs_le.mp hx).1,he,hu], by linarith only [(abs_le.mp hx).2,he]⟩
  exact ⟨hb,by linarith only [hb,hs]⟩

theorem round_shift141 (hl : 10^36 ≤ log (d:ℝ)) {x : ℝ}
    (hx : |x - 2*(log (log (d:ℝ))/log d)| ≤ 4000*(log (log (d:ℝ))/log d)^2) :
    let ℓ := log (d:ℝ)
    let u := log ℓ/ℓ
    let L := ℓ - 2*log ℓ + log 2
    ∃ q : ℕ, 2 ≤ q ∧ x-u^2 ≤ (d:ℝ)/q-L ∧ (d:ℝ)/q-L ≤ x := by
  intro ℓ u L
  obtain ⟨q,hq,hlo,hhi⟩ := ceiling141 hl (small_shift141 hl hx).2
  have hp : 0 < ℓ := by unfold ℓ; linarith only [hl]
  have he : 1 ≤ log ℓ := (le_log_iff_exp_le hp).mpr
    (by unfold ℓ; linarith only [hl,exp_one_lt_d9])
  have hb : 1/ℓ^2 ≤ u^2 := by
    unfold u
    rw [div_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ he) (sq_nonneg ℓ)
  exact ⟨q,hq,(sub_le_sub_left hb _).trans hlo,hhi⟩

theorem upper_round141 (hl : 10^36 ≤ log (d:ℝ)) :
    let ℓ := log (d:ℝ)
    let u := log ℓ/ℓ
    let L := ℓ - 2*log ℓ + log 2
    ∃ q : ℕ, 2 ≤ q ∧ 2*u+3999*u^2 ≤ (d:ℝ)/q-L ∧ (d:ℝ)/q-L ≤ 2*u+4000*u^2 := by
  intro ℓ u L
  have hx : |2*u+4000*u^2-2*u| ≤ 4000*u^2 := by
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  obtain ⟨q,hq,hlo,hhi⟩ := round_shift141 hl hx
  exact ⟨q,hq,(show 2*u+3999*u^2 = 2*u+4000*u^2-u^2 by ring).trans_le hlo,hhi⟩

theorem lower_round141 (hl : 10^36 ≤ log (d:ℝ)) :
    let ℓ := log (d:ℝ)
    let u := log ℓ/ℓ
    let L := ℓ - 2*log ℓ + log 2
    ∃ q : ℕ, 2 ≤ q ∧ 2*u-4000*u^2 ≤ (d:ℝ)/q-L ∧ (d:ℝ)/q-L ≤ 2*u-3999*u^2 := by
  intro ℓ u L
  have hx : |2*u-3999*u^2-2*u| ≤ 4000*u^2 := by
    rw [show 2*u-3999*u^2-2*u = -(3999*u^2) by ring,abs_neg,abs_of_nonneg (by positivity)]
    linarith only [sq_nonneg u]
  obtain ⟨q,hq,hlo,hhi⟩ := round_shift141 hl hx
  exact ⟨q,hq,(show 2*u-4000*u^2 = 2*u-3999*u^2-u^2 by ring).trans_le hlo,hhi⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.small_shift141
#print axioms PaperB.Overlap107.round_shift141
#print axioms PaperB.Overlap107.upper_round141
#print axioms PaperB.Overlap107.lower_round141
