module
public import Birth52

@[expose] public section

/-! Sum the cost of all births. A general nonnegative pair weight
allows both the local and unrestricted mixed differences. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
open Cells51 Moves49 Cells50

variable {u b W : ℝ} (f : LState G L → ℝ)
def term (u b : ℝ) (i : C) (x y : V) (s : LState G L) :=
  if y ∈ G.nb x then 0 else
    ∑ r ∈ choices y s, if r.1.val y = i then birth f u b x y s r else 0

def H (u b : ℝ) (w : V → V → ℝ) (i : C) (s : LState G L) :=
  ∑ x, ∑ y ∈ univ.erase x, w x y * term f u b i x y s

theorem sum_term (hb : 1 ≤ b) (hu : b ≤ u) (hw : 2 ≤ W) (h : u ≤ W*b)
    (x y : V) (ne : x ≠ y) :
    ∑ s, ∑ i, term f u b i x y s ≤ W * Cells50.total x y (inc u f x y) := by
  by_cases hy : y ∈ G.nb x
  · simp only [term,hy,ite_true,sum_const_zero]
    exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (sq_nonneg _))
  simp only [term,hy,ite_false]
  refine le_trans ?_ (pair f hb hu hw h ne hy)
  apply le_of_eq
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => Fintype.sum_ite_eq _ _

theorem sum_H (hb : 1 ≤ b) (hu : b ≤ u) (hw : 2 ≤ W) (h : u ≤ W*b)
    (w : V → V → ℝ) (hn : ∀ x y, 0 ≤ w x y) :
    ∑ i, ∑ s, H f u b w i s ≤ W * Derivative49.form u f w := by
  rw [Cells50.form,mul_sum]
  unfold H
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sum_comm,mul_left_comm]
  simp_rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_term f hb hu hw h x y (mem_erase.mp hy).1.symm) (hn x y)

theorem lift (hb : 1 ≤ b) (hu : b ≤ u) (hw : 2 ≤ W) (h : u ≤ W*b)
    (w : V → V → ℝ) (hn : ∀ x y, 0 ≤ w x y) :
    (∑ i, ∑ t, residual i b t * av b i t (J f u i)) = Moment50.conflict u f ∧
    (∑ i, ∑ t, residual i b t * av b i t (E f u b i)) ≤ energy u f ∧
    (∑ i, ∑ t, residual i b t * av b i t (H f u b w i)) ≤ W * Derivative49.form u f w := by
  simp_rw [sum_av]
  exact ⟨sum_J f u,sum_E f (by linarith) hu,sum_H f hb hu hw h w hn⟩
end Lift52
#print axioms Lift52.lift

