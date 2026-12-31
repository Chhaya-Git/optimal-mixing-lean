module
public import Columns50

@[expose] public section

/-! Transfer a predicted bounded test back to the observation. We
will use this on a test that selects its colour from the sample. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48 Copy50 Fibre44
open Draw44 (expect)
namespace Pull50
set_option maxHeartbeats 1700000
variable {Ω B : Type*} [Fintype Ω] {Y : Ω → ℝ}

lemma swap (L : Ω → B) (s t : Ω) : (redraw L).P s t = (redraw L).P t s := by
  rw [redraw_P,redraw_P]
  by_cases he : L t = L s
  · rw [size_congr L he,ind_pos he,ind_pos he.symm]
  rw [ind_neg he,ind_neg (Ne.symm he),zero_div,zero_div]

lemma symmetric (L : Ω → B) (f g : Ω → ℝ) :
    (∑ s, f s * expect (redraw L) g s) = ∑ s, expect (redraw L) f s * g s := by
  simp only [Draw44.expect,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [swap L t s]
  ring

theorem back (L : Ω → B) (F : Ω → ℝ) (hY : unitTest Y) :
    (∑ s, F s ^ 2 * expect (redraw L) Y s) ≤
      2 * (∑ s, F s ^ 2 * Y s) + 3 * condVar (redraw L) F := by
  let X := redraw L
  let a := expect X F
  let b := expect X (fun s => F s ^ 2)
  have e : ∑ s, (b s - a s ^ 2) = condVar X F := by
    rw [sum_sub_distrib, Product48.var_eq,Projection48.loss,X.sum_eq (fun s => F s ^ 2)]
    rfl
  have e' : ∑ s, (F s - a s)^2 = condVar X F := by
    rw [Product48.var_eq,Projection48.sq_loss]
  have h (s : Ω) : b s * Y s ≤ 2 * (F s ^ 2 * Y s) + 2 * (F s - a s)^2 +
      (b s - a s ^ 2) := by
    have h1 : a s ^ 2 ≤ b s := by
      have j := Projection48.convex_sq (X.P s) (fun _ => 0) F (X.nonneg s) (X.stochastic s)
      simpa only [a,b,Draw44.expect,Flags.tot,mul_zero,sum_const_zero,sub_zero] using j
    have h2 := mul_le_of_le_one_right (sub_nonneg.mpr h1) (hY s).2
    linarith only [h2,mul_nonneg (sq_nonneg (a s - 2*F s)) (hY s).1,
      mul_le_of_le_one_right (sq_nonneg (F s - a s)) (hY s).2]
  rw [symmetric L (fun s => F s ^ 2) Y]
  refine (sum_le_sum fun s _ => h s).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,e,e']
  ring

theorem pair (A D : Ω → B) (F : Ω → ℝ) (hY : unitTest Y) :
    (∑ s, F s ^ 2 * expect (redraw D) (expect (redraw A) Y) s) ≤
      4 * (∑ s, F s ^ 2 * Y s) + 6 * condVar (redraw A) F + 3 * condVar (redraw D) F := by
  linarith only [back A F hY,back D F (unit (redraw A) hY)]

end Pull50
#print axioms Pull50.back
#print axioms Pull50.pair
