module
public import Main106

@[expose] public section

/-! Start of the isolated-colouring argument. A balanced overlap is a
probability table x on pairs of colours with uniform rows and columns.
We prove the compatibility term of the pair rate inequality. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1000000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}

structure Balanced (x : Fin q → Fin q → ℝ) : Prop where
  large : 3 ≤ q
  nn : ∀ i j, 0 ≤ x i j
  row : ∀ i, ∑ j, x i j = 1 / q
  col : ∀ j, ∑ i, x i j = 1 / q

def dev (x : Fin q → Fin q → ℝ) :=
  ∑ i, ∑ j, ((q:ℝ)*x i j - 1/q)^2

def avail (x : Fin q → Fin q → ℝ) (i j : Fin q) :=
  ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase j, x a b

variable (H : Balanced x)
include H

theorem size : 2 < (q:ℝ) := by exact_mod_cast (show 2 < q from H.large)

theorem total : ∑ i, ∑ j, x i j = 1 := by
  have hp : (q:ℝ) ≠ 0 := by linarith only [size H]
  simp only [H.row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem allowed (i j : Fin q) : avail x i j = 1 - 2/(q:ℝ) + x i j := by
  have hr (a : Fin q) : (∑ b ∈ univ.erase j, x a b) = 1/(q:ℝ) - x a j :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ j)).trans (H.row a))
  have hc : (∑ a ∈ univ.erase i, ∑ b, x a b) = 1 - 1/(q:ℝ) := by
    rw [← H.row i]
    exact eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ i)).trans (total H))
  have ht : (∑ a ∈ univ.erase i, x a j) = 1/(q:ℝ) - x i j :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ i)).trans (H.col j))
  simp only [H.row] at hc
  simp only [avail,hr,sum_sub_distrib,hc,ht]
  ring

theorem positive (i j : Fin q) : 0 < avail x i j := by
  rw [allowed H]
  have hq := size H
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr ((div_lt_one (by linarith)).mpr hq)) (H.nn i j)

theorem deviation :
    dev x = (q:ℝ)^2*(∑ i, ∑ j, x i j ^ 2) - 1 := by
  have hq : (q:ℝ) ≠ 0 := by linarith only [size H]
  have he (i j : Fin q) : ((q:ℝ)*x i j - 1/q)^2 =
      (q:ℝ)^2*x i j^2 - 2*x i j + 1/(q:ℝ)^2 := by field_simp;ring
  simp only [dev,he,sum_add_distrib,sum_sub_distrib,←mul_sum,total H,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.allowed
#print axioms PaperB.Overlap107.positive
#print axioms PaperB.Overlap107.deviation
