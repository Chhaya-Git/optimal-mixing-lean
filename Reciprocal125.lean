module
public import Main116

@[expose] public section

/-! The reciprocal cycle correction has a separate value at the
forbidden loop. Beyond finitely many lengths it is controlled by
twice the quadratic cycle cost. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1400000
variable {d q : ℕ} {ℓ r : ℝ}

def invCost125 (a t : ℝ) := if t = -1 then -(2*a) else a*t^2/(1+t)

theorem inv_bound125 {a t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ 1/2) :
    ‖invCost125 a t‖ ≤ 2*(a*t^2) := by
  have h : 1/2 ≤ 1+t := by linarith only [(abs_le.mp ht).1]
  have hp : 0 < 1+t := by linarith only [h]
  rw [invCost125,ite_eq_right (by linarith only [h] : t ≠ -1),
    Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha (sq_nonneg t))]

theorem Scale.square125 (H : Scale d q ℓ r) :
    Summable (fun i : ℕ => cycleMean116 d (i+1)*(delta116 q (theta116 d (q-1)) (i+1))^2) :=
  (summable_nat_add_iff
    (f:=fun n => cycleMean116 d n * delta116 q (theta116 d (q-1)) n ^ 2) 1).mpr
    H.cycle_summable116

theorem Scale.inverse125 (H : Scale d q ℓ r) :
    Summable (fun i : ℕ => invCost125 (cycleMean116 d (i+1))
      (delta116 q (theta116 d (q-1)) (i+1))) := by
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith only [H.dp,H.many])
  obtain ⟨b,C,hb,he,h⟩ := H.geometric116
  have ht := delta_small116 hd hb (by linarith only [he]) h
  refine (summable_nat_add_iff (f:=fun n => invCost125 (cycleMean116 d n)
    (delta116 q (theta116 d (q-1)) n)) 1).mpr ?_
  refine Summable.of_norm_bounded_eventually (H.cycle_summable116.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht] with n hn
  exact inv_bound125 (cycleMean_nn116 hd n) hn

end PaperB.Overlap107
#print axioms PaperB.Overlap107.inv_bound125
#print axioms PaperB.Overlap107.Scale.square125
#print axioms PaperB.Overlap107.Scale.inverse125
