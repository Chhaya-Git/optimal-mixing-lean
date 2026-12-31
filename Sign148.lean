module
public import Main147
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! A one-term bound on the logarithm with the shifted denominator 2q−1. -/
noncomputable section
namespace PaperB.Overlap107
open Real

variable {d q : ℕ}

def allRate148 (d q : ℕ) : ℝ :=
  log (q:ℝ) + (d:ℝ)/2 * log (1-1/(q:ℝ))

theorem rate_bound148 (hq : 2 ≤ q) :
    allRate148 d q ≤ log (q:ℝ) - d/(2*(q:ℝ)-1) := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (1:ℝ) < q := by linarith
  have hp : 0 < 2*(q:ℝ)-1 := by linarith
  let x := 1/(2*(q:ℝ)-1)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have hlog := Real.sum_range_le_log_div hx.le hx' 1
  have he : (1+x)/(1-x) = (1-1/(q:ℝ))⁻¹ := by
    have hpos : (0:ℝ) < q := by linarith
    have hne : 1-1/(q:ℝ) ≠ 0 :=
      (sub_pos.mpr ((div_lt_iff₀ hpos).2 (by linarith only [hq']))).ne'
    rw [← one_div (1-1/(q:ℝ)), div_eq_div_iff (sub_pos.mpr hx').ne' hne]
    unfold x
    field_simp
    ring
  rw [he,log_inv] at hlog
  simp only [Finset.sum_range_one, Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)
  unfold x at hmul
  unfold allRate148
  rw [mul_one_div] at hmul
  linarith only [hmul]

theorem impossible148 (hq : 2 ≤ q) (hd : 2*(q:ℝ)*log q ≤ (d:ℝ)) :
    allRate148 d q < 0 := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < 2*(q:ℝ)-1 := by linarith
  have hl : 0 < log (q:ℝ) := log_pos (by linarith)
  apply lt_of_le_of_lt (rate_bound148 hq)
  exact sub_neg.mpr ((lt_div_iff₀ hp).2 (by linarith only [hl,hd]))

theorem near_zero148 (hq : 2 ≤ q) (hd : (2*(q:ℝ)-1)*log q - 2 ≤ (d:ℝ)) :
    allRate148 d q ≤ 3/(q:ℝ) := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < 2*(q:ℝ)-1 := by linarith
  have hpos : 0 < (q:ℝ) := by linarith
  apply (rate_bound148 hq).trans
  calc
    _ ≤ 2/(2*(q:ℝ)-1) := by
      rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ hp]
      linarith only [hd]
    _ ≤ 3/(q:ℝ) := (div_le_div_iff₀ hp hpos).mpr (by linarith)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rate_bound148
#print axioms PaperB.Overlap107.impossible148
#print axioms PaperB.Overlap107.near_zero148
