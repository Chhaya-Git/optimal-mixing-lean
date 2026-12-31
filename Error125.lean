module
public import Cells125

@[expose] public section

/-! Within the retained cells a small predicted value is charged to
the reciprocal. A large predicted value at a bad outcome is charged
to the squared discrepancy. Unretained outcomes are paid in full. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000

theorem error125 {Ω I : Type} [Fintype Ω] {p : Ω → ℝ} (hp : Law p)
    (X : Ω → ℝ) (G : Ω → Prop) (Y : Ω → I) (S : Finset I) (r : I → ℝ)
    (hr : ∀ w, G w → 0 < r (Y w)) (hn : ∀ i, 0 ≤ r i) {a : ℝ} (ha : 0 < a) :
    bad125 p X G a ≤
      (1 - ∑ w, if Y w ∈ S then p w * 1 else 0) +
      2*a * (∑ w, if Y w ∈ S then p w * (1/r (Y w)) else 0) +
      (∑ w, p w * (X w - (if Y w ∈ S then r (Y w) else 0))^2) / a^2 := by
  have he (g : Ω → ℝ) : 1 - ∑ w, g w = ∑ w, (p w - g w) := by
    rw [sum_sub_distrib,hp.total]
  rw [bad125,he,mul_sum,sum_div,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hw := hp.nn w
  by_cases hs : Y w ∈ S
  · simp only [ite_eq_left hs,mul_one,sub_self,zero_add]
    have hi : 0 ≤ 2*a*(p w*(1/r (Y w))) := by
      have h := hn (Y w)
      positivity
    have ht : 0 ≤ p w * (X w - r (Y w))^2 / a^2 := by positivity
    split
    · rename_i hb
      rcases le_or_gt (r (Y w)) (2*a) with h|h
      · refine le_add_of_le_of_nonneg ?_ ht
        have hl : 1 ≤ 2*a*(1/r (Y w)) := by
          rw [mul_one_div,le_div_iff₀ (hr w hb.1),one_mul]
          exact h
        rw [mul_left_comm (2*a)]
        exact le_mul_of_one_le_right hw hl
      refine le_add_of_nonneg_of_le hi ?_
      rw [le_div_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hw
      rw [←neg_sq (X w - r (Y w))]
      exact pow_le_pow_left₀ ha.le (by linarith only [hb.2,h]) 2
    exact add_nonneg hi ht
  simp only [ite_eq_right hs,sub_zero,mul_zero,add_zero]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  split
  · exact le_rfl
  exact hw

end PaperB.Overlap107
#print axioms PaperB.Overlap107.error125
