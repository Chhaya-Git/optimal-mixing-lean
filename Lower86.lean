module
public import Tangent84

@[expose] public section

namespace PaperB.Draw84

/-- After one draw at least j of the j+1 required names remain.
Excluding a spare name from the remaining draws only helps coverage. -/
theorem ratio_lower {Q d j : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d) (hj : j < Q) :
    cover (1/(Q:ℝ)) d (j+1) ≤ cover (1/((Q:ℝ)-1)) (d-1) j ∧
    cover (1/((Q:ℝ)-1)) (d-1) j ≤ cover (1/((Q:ℝ)-1)) d j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  have hq : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Q := by linarith
  have hq1 : 0 < (Q : ℝ) - 1 := by linarith
  have hjq : (j : ℝ) + 1 ≤ Q := by exact_mod_cast (show j + 1 ≤ Q from hj)
  have hy : (j : ℝ) * (1 / ((Q : ℝ) - 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hq1]
    linarith
  refine ⟨?_, cover_mono (by positivity) j hy n⟩
  let x := 1 / (Q : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := (div_lt_one hq0).mpr (by linarith)
  have hm : ((j : ℝ) + 1) * x ≤ 1 := by
    unfold x
    rw [mul_one_div, div_le_one hq0]
    exact hjq
  have hmiss := miss_next hx.le n j hm
  have hdiff : 0 ≤ cover x n j - cover x n (j+1) :=
    (mul_nonneg (pow_nonneg (sub_pos.mpr hx1).le n)
      (cover_nonneg hx.le n j (by nlinarith))).trans hmiss
  have hid : x / (1 - x) = 1 / ((Q : ℝ) - 1) := by
    unfold x
    field_simp
  calc
    cover x (n+1) (j+1) ≤ cover x n j := by
      rw [cover]
      linarith only [mul_nonneg (sub_nonneg.mpr hm) hdiff]
    _ ≤ cover (1/((Q:ℝ)-1)) n j := by
      rw [cover_sub_succ hx1.ne n j, hid] at hmiss
      exact le_of_mul_le_mul_left hmiss (pow_pos (sub_pos.mpr hx1) n)

end PaperB.Draw84
#print axioms PaperB.Draw84.ratio_lower
