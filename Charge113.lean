module
public import Flag113

@[expose] public section

/-! Summing over marked cells costs at most 12 times their count
divided by the number of colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem Scale.onRow113_le (H : Scale d q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q) (c : Cell q) :
    ∑ b, onRow113 t I b c ≤ 6/(q:ℝ) := by
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single c.1]
  · by_cases h : c.1 ∈ I
    · simp only [onRow113,h,and_self,ite_true]
      linarith only [row_abs113 ht c.1,H.good_mass112 (hi _ h),show 6/(q:ℝ) = 2*(3/q) by ring]
    simp [onRow113,h]; positivity
  · exact fun i _ h => by simp [onRow113,h]
  simp

theorem Scale.onCol113_le (H : Scale d q ℓ r) (ht : Law t)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) (c : Cell q) :
    ∑ b, onCol113 t J b c ≤ 6/(q:ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  rw [sum_eq_single c.2]
  · by_cases h : c.2 ∈ J
    · simp only [onCol113,h,and_self,ite_true]
      linarith only [col_abs113 ht c.2,H.good_mass112 (hj _ h),show 6/(q:ℝ) = 2*(3/q) by ring]
    simp [onCol113,h]; positivity
  · exact fun j _ h => by simp [onCol113,h]
  simp

theorem Scale.flagged113_le (H : Scale d q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    ∑ b, flaggedCost113 I J t b ≤ ((largeCells t).card:ℝ) * (12/(q:ℝ)) := by
  refine (sum_le_sum (s:=univ) fun b _ => flagged_cover113 I J t b).trans ?_
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [sum_add_distrib]
  exact (add_le_add (H.onRow113_le ht hi c) (H.onCol113_le ht hj c)).trans_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.flagged113_le
