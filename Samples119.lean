module
public import Reflect119

@[expose] public section

/-! The sum of a scalar Gaussian on a grid of size K n is O(√n). -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {m n K : ℕ} {b : ℝ}

def peakCost119 (K : ℕ) (b : ℝ) := 2*(4 + 4/(b*(2*π/K)^2))

theorem cost_pos119 (K : ℕ) (hb : 0 < b) : 0 < peakCost119 K b := by
  unfold peakCost119
  positivity

theorem sample_sum119 (hK : 0 < K) (hn : 0 < n) (hm : m = K*n) (hb : 0 < b) :
    (∑ i : Fin m, exp (-b*n*(arc119 i)^2)) ≤ peakCost119 K b * √n := by
  let a := b*(2*π/K)^2
  let f (j : ℕ) := exp (-a*j^2/(√n)^2)
  have he (i : Fin m) : exp (-b*n*(arc119 i)^2) = f (min i.val (m-i.val)) := by
    rw [←sq_abs (arc119 i),arc_abs119]
    unfold f a
    rw [sq_sqrt (by positivity : (0:ℝ) ≤ n),show (m:ℝ) = (K:ℝ)*n by exact_mod_cast hm]
    congr 1
    field_simp
  have ha : 0 < a := by unfold a; positivity
  have hs := smooth_sum119 ha (one_le_sqrt.mpr (by exact_mod_cast hn : (1:ℝ) ≤ n)) (m+1)
  rw [sum_congr rfl (fun i _ => he i)]
  refine (reflect119 m f (fun _ => (exp_pos _).le)).trans ?_
  exact (mul_le_mul_of_nonneg_left hs zero_le_two).trans_eq (mul_assoc _ _ _).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cost_pos119
#print axioms PaperB.Overlap107.sample_sum119
