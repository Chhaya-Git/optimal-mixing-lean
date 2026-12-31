module
public import TailScale111

@[expose] public section

/-! The remaining small-cell tests at the explicit transition scale. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {I J : Finset (Fin q)} {t : Cell q → ℝ}

theorem Scale.cell_upper111 (H : Scale (d+2) q ℓ r) (ht : Law t) (he : largeCells t = ∅)
    (i j : Fin q) (hi : |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (d:ℝ)*mix111 t u (i,j) ≤ ℓ/30 := by
  have hp : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hx : ((q:ℝ)-1)*t (i,j) ≤ 1/40 := by
    by_contra! h
    have hm : (i,j) ∈ largeCells t := mem_filter.mpr ⟨mem_univ _,h.le⟩
    simp [he] at hm
  have h₁ : ((q:ℝ)-1)*lineRow t i ≤ 2 := by
    linarith only [(abs_le.mp hi).2,H.tol_bounds.2.1]
  have h₂ : lineCol t j ≤ 1/80 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [(abs_le.mp hj).2,H.tol_bounds.2.1,H.many]
  have hy : ((q:ℝ)-1)*product111 t (i,j) ≤ 1/40 := by
    rw [product111,←mul_assoc]
    exact (mul_le_mul h₁ h₂ ((col_law111 ht).nn j) (by norm_num)).trans (by norm_num)
  have hz : ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/40 := by
    rw [mix_eq111]
    linarith only [mul_le_mul_of_nonneg_left hx hu.1,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu.2)]
  have hd : (d:ℝ) ≤ (4*ℓ/3)*((q:ℝ)-1) := by
    have heq := H.eqn
    push_cast at heq
    have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
    linarith only [heq,mul_le_mul_of_nonneg_right H.high H.qp.le,
      mul_le_mul_of_nonneg_left H.many hℓ,hℓ]
  refine (mul_le_mul_of_nonneg_right hd ((mix_law111 ht hu).nn _)).trans ?_
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ ℓ by linarith only [H.lp])]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.cell_upper111
