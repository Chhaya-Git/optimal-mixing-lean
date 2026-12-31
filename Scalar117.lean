module
public import RowTest117

@[expose] public section

/-! The gain from the test obtained by dividing each row average
by the degree. E is the squared norm and B the squared norm of
the projection onto functions constant on each row. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

theorem scalar_test117 {E B d t U F : ℝ}
    (hd : 1 ≤ d) (ht : d*|t| ≤ 3/100)
    (he : 0 ≤ E) (hb : 0 ≤ B) (hr : 2*d*B ≤ (d+1/10)*E)
    (hu : U = E - (1-1/d^2)*B)
    (hf : F ≤ t^2 * U + (1-t)^2 * (B/d^2)) :
    (1/2 + 1/(4*d))*E ≤ 2*(E-(1-1/d)*B) - (U + (d-1)*F) := by
  have hp : 0 < d := by linarith
  have hu' : U ≤ E := by
    have hz : 0 ≤ 1-1/d^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
    linarith only [hu,mul_nonneg hz hb]
  have ht' : |t| ≤ 3/100 := (le_mul_of_one_le_left (abs_nonneg _) hd).trans ht
  have h₁ : d^2*t^2 ≤ 1/100 := by
    have h := pow_le_pow_left₀ (mul_nonneg hp.le (abs_nonneg _)) ht 2
    rw [mul_pow,sq_abs] at h
    linarith only [h]
  have h₂ : (1-t)^2 ≤ 11/10 := by
    obtain ⟨h,h'⟩ := abs_le.mp ht'
    nlinarith
  have h₃ : d^2*F ≤ E/100 + (11/10)*B := by
    have h := mul_le_mul_of_nonneg_left (hf.trans (add_le_add
      (mul_le_mul_of_nonneg_left hu' (sq_nonneg t))
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))) (sq_nonneg d)
    rw [mul_add,←mul_assoc,mul_left_comm (d^2) (11/10),mul_div_cancel₀ _ (by positivity)] at h
    linarith only [h,mul_le_mul_of_nonneg_right h₁ he]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hd)
  have h₅ := mul_le_mul_of_nonneg_left hr (show 0 ≤ d-9/10 by linarith only [hd])
  rw [hu]
  field_simp
  linarith only [h₄,h₅,he,hb,mul_nonneg hp.le he]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scalar_test117
