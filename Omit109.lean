module
public import Heavy109

@[expose] public section

/-! Charge the missing diagonal coordinate and the removed column to
the clipped sum, and only to that sum. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

def omitCost (x : Fin q → Fin q → ℝ) (r : ℝ) (i : Fin q) :=
  min 1 (r*(1-R x i i)) + r*(1-R x i i)

theorem omit_single (B : Balanced x) (H : Scale d q ℓ r) (i : Fin q) :
    cell x (i,i) * omitCost x r i ≤
      (1+r)/(q:ℝ) * min 1 (r*(1-R x i i)) := by
  have hp := H.qp
  have hr : 1 ≤ r := by linarith only [H.low]
  have hr' : 0 ≤ r := by linarith only [hr]
  have hj := diag108 B i
  have hw := B.nn i i
  have hu : cell x (i,i) ≤ 1/(q:ℝ) := by
    rw [le_div_iff₀ hp,mul_comm]
    exact sub_nonneg.mp hj
  have hv : 1-R x i i ≤ min 1 (r*(1-R x i i)) :=
    le_min (sub_le_self _ (mul_nonneg hp.le hw)) (le_mul_of_one_le_left hj hr)
  have hd := mul_le_mul_of_nonneg_left hv hr'
  have hs : 0 ≤ omitCost x r i :=
    add_nonneg (hj.trans hv) (mul_nonneg hr' hj)
  refine (mul_le_mul_of_nonneg_right hu hs).trans ?_
  rw [show (1+r)/(q:ℝ) = (1/(q:ℝ))*(1+r) by ring,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold omitCost
  linarith only [hd]

theorem omit_sum (D : Profile x P) (H : Scale d q ℓ r) :
    (∑ a ∈ sources108 x P, cell x a * omitCost x r a.1) ≤ 1/100*clipped x r := by
  rw [source_diagonal]
  refine (sum_le_sum fun i _ => omit_single D.bal H i).trans ?_
  rw [←mul_sum]
  have hclip (i) : 0 ≤ min 1 (r*(1-R x i i)) :=
    le_min zero_le_one (mul_nonneg (by linarith only [H.low]) (diag108 D.bal i))
  have ht : sourceRows x P ⊆ J x := filter_subset _ _
  have hs : (∑ i ∈ sourceRows x P, min 1 (r*(1-R x i i))) ≤ clipped x r :=
    sum_le_sum_of_subset_of_nonneg ht fun i _ _ => hclip i
  exact mul_le_mul H.omit109.2 hs (sum_nonneg fun i _ => hclip i) (by norm_num)

theorem hsrc_sum (D : Profile x P) :
    (∑ a ∈ sources108 x P, cell x a * hsrc x P a) ≤ hbar x P :=
  sum_le_sum_of_subset_of_nonneg (f:=fun a => cell x a * hsrc x P a)
    (subset_univ _) fun a _ _ => mul_nonneg ((cell_law D.bal).nn a) (hell_nonneg _ _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.omit_sum
#print axioms PaperB.Overlap107.hsrc_sum

