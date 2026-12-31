module
public import Rare112

@[expose] public section

/-! If the deleted column has no large entry and each row marginal
is small, its intersection with every row stays small throughout the
interpolation. The same holds with the two axes exchanged. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {q D : ℕ} {ℓ r u : ℝ} {t : Cell q → ℝ} {i j : Fin q}

theorem rare_mix112 (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hc : (i,j) ∉ largeCells t)
    (hp : ((q:ℝ)-1)*product111 t (i,j) ≤ 1/20) :
    ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/20 := by
  have hx : ((q:ℝ)-1)*t (i,j) ≤ 1/40 :=
    le_of_not_ge fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [mix_eq111]
  linarith only [mul_le_mul_of_nonneg_left hx hu.1,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu.2),hu.1]

theorem Scale.rare_row112 (H : Scale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineRow t i-1| ≤ tol q) (hc : (i,j) ∉ largeCells t)
    (hm : lineCol t j ≤ 1/50) :
    ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/20 := by
  refine rare_mix112 hu hc ?_
  have hr : ((q:ℝ)-1)*lineRow t i ≤ 2 := by
    linarith only [(abs_le.mp hg).2,H.tol_bounds.2.1]
  rw [product111,←mul_assoc]
  exact (mul_le_mul hr hm ((col_law111 ht).nn _) (by norm_num)).trans (by norm_num)

theorem Scale.rare_col112 (H : Scale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) (hc : (i,j) ∉ largeCells t)
    (hm : lineRow t i ≤ 1/50) :
    ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/20 := by
  refine rare_mix112 hu hc ?_
  have hr : ((q:ℝ)-1)*lineCol t j ≤ 2 := by
    linarith only [(abs_le.mp hg).2,H.tol_bounds.2.1]
  rw [product111,mul_comm (lineRow t i),←mul_assoc]
  exact (mul_le_mul hr hm ((lineRow_law ht).nn _) (by norm_num)).trans (by norm_num)

theorem Scale.rare_row_all112 (H : Scale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineRow t i-1| ≤ tol q) (hc : ∀ j, (i,j) ∉ largeCells t)
    (hm : ∀ j, lineCol t j ≤ 1/50) :
    ∀ j, mix111 t u (i,j) ≤ 1/(20*((q:ℝ)-1)) := by
  intro j
  have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
  rw [le_div_iff₀ (by positivity)]
  linarith only [H.rare_row112 ht hu hg (hc j) (hm j)]

theorem Scale.rare_col_all112 (H : Scale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) (hc : ∀ i, (i,j) ∉ largeCells t)
    (hm : ∀ i, lineRow t i ≤ 1/50) :
    ∀ i, mix111 t u (i,j) ≤ 1/(20*((q:ℝ)-1)) := by
  intro i
  have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
  rw [le_div_iff₀ (by positivity)]
  linarith only [H.rare_col112 ht hu hg (hc i) (hm i)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rare_mix112
#print axioms PaperB.Overlap107.Scale.rare_row112
#print axioms PaperB.Overlap107.Scale.rare_col112
#print axioms PaperB.Overlap107.Scale.rare_row_all112
#print axioms PaperB.Overlap107.Scale.rare_col_all112
