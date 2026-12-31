module
public import ListCap106
public import ListScale106

@[expose] public section

/-! Variance and the local derivative at the same scale K. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48 Weights49 Flags.Secant.Adaptive
namespace HighListFeasible106
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y : V} {i : ↥(L x)}

open Feasible49 (weight near bound off avoid)
open HighWeights106 (nonneg)

variable (H : High105.Frame G L ℓ K)
    (hc : cap (Fintype.card C) ℓ ≤ 1)
include H

include hc in
theorem local_bound (hsub : ∀ y, G.nb y ⊆ A.nb y) (F : Env G L x i → ℝ) :
    2 * Graph48.localSum (mark G L x i) K F (Shape45.S G x x x) +
      (∑ y, frac G (Fintype.card C) ℓ x y *
        condVar (experiment (mark G L x i) {y} (lim K)) F) ≤
      300 * ∑ y ∈ univ.erase x, weight A G (Fintype.card C) ℓ x y *
        Derivative49.site K F y := by
  let v y := condVar (experiment (mark G L x i) {y} (lim K)) F
  let w := weight A G (Fintype.card C) ℓ x
  let B := ∑ y ∈ univ.erase x, w y * v y
  have hv y : 0 ≤ v y :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
      ((experiment _ _ _).nonneg _ _) (sq_nonneg _)
  have first : Graph48.localSum (mark G L x i) K F (Shape45.S G x x x) ≤ B := by
    have sub : Shape45.S G x x x ⊆ univ.erase x :=
      fun y hy => mem_erase.mpr ⟨avoid G x y hy, mem_univ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun y _ _ => mul_nonneg (nonneg H A x y) (hv y)))
    refine sum_le_sum fun y hy => ?_
    have one : w y = 1 := ite_eq_left (near A x (mem_insert_of_mem
      (hsub x (Shape45.S_sub G x x x hy))))
    change v y ≤ w y * v y
    rw [one, one_mul]
  have more : (∑ y, frac G (Fintype.card C) ℓ x y * v y) ≤ B := by
    rw [← add_sum_erase _ _ (mem_univ x), off, zero_mul, zero_add]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (dominates H hc A x y) (hv y)
  refine (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 2)) more).trans ?_
  rw [show 2 * B + B = 3 * B by ring, show (300:ℝ) = 3 * (100) by ring, mul_assoc 3]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (HighListScale106.variance (by linarith only [H.scale,H.min]) F y) (nonneg H A x y)

end HighListFeasible106
end

#print axioms HighListFeasible106.local_bound
