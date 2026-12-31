module
public import Incidence89

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real

variable {V : Type*} [Fintype V] {d : ℕ}

/-- The spectral error is linear in the target size and in the number
of sites excluded from the test. -/
theorem cutError_upper (hd : 0 < d) (Y T : Finset V) :
    cutError d Y T ≤ 5 * ((T.card : ℝ) + Yᶜ.card) / sqrt d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : 2 * sqrt T.card * sqrt (Yᶜ.card) ≤ (T.card : ℝ) + Yᶜ.card := by
    nlinarith only [sq_nonneg (sqrt T.card - sqrt (Yᶜ.card)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T.card),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Yᶜ.card)]
  unfold cutError
  rw [div_le_div_iff₀ hd' (Real.sqrt_pos.mpr hd')]
  calc
    _ = 5 * (2 * sqrt T.card * sqrt (Yᶜ.card)) * (sqrt d)^2 := by ring
    _ ≤ _ := by
      rw [Real.sq_sqrt hd'.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hd'.le

/-- Uniform cost for the combined exterior and flexible incidences. -/
theorem cutError_combined (hd : 0 < d) (Y B F : Finset V)
    {D θ : ℝ} (hθ : 0 ≤ θ) (hD : θ ≤ D) :
    D * cutError d Y B + θ * cutError d Y F ≤
      5 * D * ((B.card : ℝ) + F.card + 2 * Yᶜ.card) / sqrt d := by
  have hD₀ := hθ.trans hD
  have hF : 0 ≤ cutError d Y F := by unfold cutError; positivity
  calc
    _ ≤ D * (5 * ((B.card : ℝ) + Yᶜ.card) / sqrt d) +
        D * (5 * ((F.card : ℝ) + Yᶜ.card) / sqrt d) :=
      add_le_add (mul_le_mul_of_nonneg_left (cutError_upper hd Y B) hD₀)
        (mul_le_mul hD (cutError_upper hd Y F) hF hD₀)
    _ = _ := by ring

end PaperB.Penalty87

#print axioms PaperB.Penalty87.cutError_upper
#print axioms PaperB.Penalty87.cutError_combined
