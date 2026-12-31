module
public import TraceDecay116
public import WalkTrace116
public import CycleSum116
public import Triangle116

@[expose] public section

/-! Trace estimates with all numerical inputs supplied by the
transition region. No diagonalizability hypothesis is required. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem geometric116 :
    ∃ b C : ℝ, 0 < b ∧ (d:ℝ)*b^2 = 1/4 ∧
      ∀ n : ℕ, 1 ≤ n → |delta116 q (theta116 d (q-1)) n| ≤ C*b^n := by
  have hq : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith only [H.many])
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  have hx := H.qp
  let b := √(1/(4*(d:ℝ)))
  have hb : 0 < b := by unfold b; positivity
  have he : (d:ℝ)*b^2 = 1/4 := by
    unfold b
    rw [sq_sqrt (by positivity)]
    field_simp
  have hb' : b ≤ 1 := by
    nlinarith only [le_mul_of_one_le_left (sq_nonneg b) hd,he]
  have ht : |theta116 d (q-1)| ≤ b^2/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [H.theta116_small.1,H.theta116_small.2,he]
  have hsmall : (d:ℝ)*(4/(q:ℝ))^2 ≤ 1/16 := by
    have hr : r ≤ ℓ^2 := H.high.trans (by nlinarith only [H.lp])
    rw [H.eqn,show r*q*(4/(q:ℝ))^2 = 16*r/q by field_simp; ring]
    have h1 : 16*r/q ≤ 16*ℓ^2/q := div_le_div_of_nonneg_right
      (by linarith only [hr]) hx.le
    rw [show 16*ℓ^2/q = (4/9)*(36*ℓ^2/q) by ring] at h1
    linarith only [h1,H.theta116_small.2]
  have ha : |base116 q (theta116 d (q-1))| ≤ b/2 := by
    refine H.transitions116.2.2.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hsmall,he]
  exact ⟨b,_,hb,he,trace_decay116 hq hb hb' ha ht⟩

theorem cycle_summable116 :
    Summable (fun n : ℕ => cycleMean116 d n * delta116 q (theta116 d (q-1)) n ^ 2) := by
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith only [H.dp,H.many])
  obtain ⟨b,C,hb,he,h⟩ := H.geometric116
  exact summable116 hd hb (by linarith only [he]) h

theorem walk_pos116 (n : ℕ) (hn : 2 ≤ n) :
    0 < 1 + delta116 q (theta116 d (q-1)) n := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  exact trace_pos116 hq H.transitions116.1 H.transitions116.2.1 hn

theorem delta_three116 : 0 < delta116 q (theta116 d (q-1)) 3 ∧
    |(q:ℝ)^2*delta116 q (theta116 d (q-1)) 3 -
      (3*((q:ℝ)*exp (-r))-1)| ≤ 2000*ℓ^3/q := by
  have hq : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith only [H.many])
  have ht := trace_triangle116 hq (theta116 d (q-1))
  rw [eq_sub_of_add_eq' ht]
  exact ⟨H.triangle_pos116,H.triangle_estimate116⟩

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.geometric116
#print axioms PaperB.Overlap107.Scale.cycle_summable116
#print axioms PaperB.Overlap107.Scale.walk_pos116
#print axioms PaperB.Overlap107.Scale.delta_three116
