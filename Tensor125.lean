module
public import Poisson125
public import Boxes125
public import Reciprocal125

@[expose] public section

/-! Tensorization of the finite list of independent cycle counts. A forbidden
length contributes only at count zero to the reciprocal moment. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

def law125 (a : ℕ → ℝ) {k : ℕ} (x : Fin k → ℕ) := ∏ i : Fin k, pois125 (a i.val) (x i)

def tilt125 (a t : ℕ → ℝ) {k : ℕ} (x : Fin k → ℕ) :=
  ∏ i : Fin k, ratio125 (a i.val) (t i.val) (x i)

theorem law_nn125 {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {k : ℕ} (x : Fin k → ℕ) :
    0 ≤ law125 a x := prod_nonneg fun i _ => pois_nn125 (ha i.val) (x i)

theorem tilt_pos125 (a t : ℕ → ℝ) {k : ℕ} (x : Fin k → ℕ)
    (h : ∀ i : Fin k, x i = 0 ∨ 0 < 1+t i.val) : 0 < tilt125 a t x := by
  refine prod_pos fun i _ => ?_
  rcases h i with hi|hi
  · rw [ratio125,hi,pow_zero,mul_one]
    exact exp_pos _
  exact ratio_pos125 _ hi _

theorem mass_limit125 (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun n => ∑ x ∈ box125 k n, law125 a x) atTop (nhds 1) := by
  simpa only [prod_const_one,law125] using
    box_limit125 (fun i : Fin k => pois125 (a i.val)) (fun _ => 1)
      (fun i => pois_sum125 (a i.val))

theorem square_limit125 (a t : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun n => ∑ x ∈ box125 k n, law125 a x * (tilt125 a t x)^2) atTop
      (nhds (∏ i : Fin k, exp (a i.val * (t i.val)^2))) := by
  simpa only [law125,tilt125,prod_mul_distrib,prod_pow] using
    box_limit125 (fun i : Fin k => fun j =>
      pois125 (a i.val) j * (ratio125 (a i.val) (t i.val) j)^2)
        (fun i => exp (a i.val * (t i.val)^2)) (fun i => square_sum125 _ _)

theorem inverse_limit125 (a t : ℕ → ℝ) (k : ℕ) (h : ∀ i, t i = -1 ∨ 0 < 1+t i) :
    Tendsto (fun n => ∑ x ∈ box125 k n, law125 a x / tilt125 a t x) atTop
      (nhds (∏ i : Fin k, exp (invCost125 (a i.val) (t i.val)))) := by
  have he (i : ℕ) : HasSum (fun j => pois125 (a i) j / ratio125 (a i) (t i) j)
      (exp (invCost125 (a i) (t i))) := by
    rcases h i with hi|hi
    · rw [hi,invCost125,ite_eq_left rfl]
      exact inverse_loop125 _
    rw [invCost125,ite_eq_right (by linarith only [hi] : t i ≠ -1)]
    exact inverse_sum125 _ _ hi
  simpa only [law125,tilt125,prod_div_distrib] using
    box_limit125 (fun i : Fin k => fun j => pois125 (a i.val) j / ratio125 (a i.val) (t i.val) j)
        (fun i => exp (invCost125 (a i.val) (t i.val))) (fun i => he i.val)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.law_nn125
#print axioms PaperB.Overlap107.tilt_pos125
#print axioms PaperB.Overlap107.mass_limit125
#print axioms PaperB.Overlap107.square_limit125
#print axioms PaperB.Overlap107.inverse_limit125
