module
public import EigenStep116

@[expose] public section

/-! Classify eigenvalues on the mean-zero space. The argument never
divides by the eigenvalue and does not assume diagonalizability. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q : ℕ} {θ : ℝ} {z : ℂ} {f : Fin q → Fin q → ℂ}

theorem eigen_class116 (hq : 2 ≤ q)
    (hz : (∑ i, row116 f i) = 0)
    (hf : ∃ i j, i ≠ j ∧ f i j ≠ 0)
    (he : ∀ i j, i ≠ j → step116 θ f i j = z*f i j) :
    z^2 + ((((1-θ)/((q:ℝ)-1)):ℝ):ℂ)*z - (θ:ℂ) = 0 ∨ z^2 = (θ:ℂ)^2 := by
  by_cases h : ∀ i, row116 f i = 0
  · right
    have hh (i j) (hij : i ≠ j) : z*f i j = (θ:ℂ)*f j i := by
      rw [←he _ _ hij,step116,ite_eq_right hij]
      change _ * row116 f j + _ = _
      rw [h,mul_zero,zero_add]
    obtain ⟨i,j,hij,hf'⟩ := hf
    apply mul_right_cancel₀ hf'
    rw [sq,sq,mul_assoc,hh i j hij,mul_left_comm,hh j i (Ne.symm hij),mul_assoc]
  left
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hrow : z*row116 f i =
      -((((1-θ)/((q:ℝ)-1)):ℝ):ℂ)*row116 f i + (θ:ℂ)*col116 f i := by
    rw [←step_row116 θ f hz i,row116,row116,mul_sum]
    exact sum_congr rfl fun j hj => (he i j (Ne.symm (mem_erase.mp hj).1)).symm
  have hcol : z*col116 f i = row116 f i := by
    refine Eq.trans ?_ (step_col116 hq θ f i)
    rw [col116,col116,mul_sum]
    exact sum_congr rfl fun j hj => (he j i (mem_erase.mp hj).1).symm
  apply mul_right_cancel₀ hi
  linear_combination z*hrow + (θ:ℂ)*hcol

theorem eigen_norm116 (hq : 2 ≤ q) (ht : |θ| ≤ 1)
    (hz : (∑ i, row116 f i) = 0)
    (hf : ∃ i j, i ≠ j ∧ f i j ≠ 0)
    (he : ∀ i j, i ≠ j → step116 θ f i j = z*f i j) :
    ‖z‖^2 ≤ ((1+|θ|)/((q:ℝ)-1))*‖z‖ + |θ| := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)-1 := by linarith
  rcases eigen_class116 hq hz hf he with h|h
  · let a := (1-θ)/((q:ℝ)-1)
    have ha : |a| ≤ (1+|θ|)/((q:ℝ)-1) := by
      rw [show |a| = |1-θ|/((q:ℝ)-1) by rw [abs_div,abs_of_pos hp]]
      exact div_le_div_of_nonneg_right (by simpa using abs_sub 1 θ) hp.le
    have hroot : z^2 = -(a:ℂ)*z + (θ:ℂ) := by
      unfold a
      linear_combination h
    rw [←norm_pow,hroot]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) le_rfl
  · rw [←norm_pow,h,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (show |θ|^2 ≤ |θ| by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg θ) ht).trans (le_add_of_nonneg_left (by positivity))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.eigen_class116
#print axioms PaperB.Overlap107.eigen_norm116
