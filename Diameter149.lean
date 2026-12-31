module
public import Point149

@[expose] public section

/-! Sharp optimisation of the two signs for the recolouring distance. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} [Nonempty (Fin q)]

theorem optimize149 {a b c n : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → t*a ≤ n*b + c*n/4*t^2) :
    a ≤ n * sqrt (c*b) := by
  let z := sqrt (c*b)
  have hz : z^2 = c*b := sq_sqrt (by positivity)
  have ht : 0 < 2*z/c := by unfold z; positivity
  apply le_of_mul_le_mul_left ((h _ ht).trans_eq ?_) ht
  change _ = _ * (n * z)
  field_simp
  nlinarith only [congrArg (fun x : ℝ => n*x) hz]

theorem diameter149 (h : LS G d q) (hd : 0 < coefficient d) (hq : 2 ≤ q)
    (hc : linked140 G q) (x y : G.State (Fin q)) :
    (dist149 G x y:ℝ) ≤ 2 * Fintype.card V * sqrt (coefficient d * log q) := by
  let F (s : G.State (Fin q)) : ℝ := dist149 G x s
  have hb : 0 < log (q:ℝ) := log_pos (by exact_mod_cast hq)
  have hi := optimize149 hb hd (point149 h hd.le F (dist_lip149 hc x) y)
  have hj := optimize149 hb hd (point149 h hd.le (fun s => - F s) (by
    intro v i j hij
    rw [neg_sub_neg,abs_sub_comm]
    exact dist_lip149 hc x v i j hij) x)
  have he : F x = 0 := by simp [F,dist_self149]
  have hu : tot G.uniform (fun s => -F s) = -tot G.uniform F := by
    simp [tot,mul_neg,sum_neg_distrib]
  rw [hu,he] at hj
  change F y ≤ _
  linarith only [hi,hj]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.optimize149
#print axioms PaperB.Overlap107.diameter149
