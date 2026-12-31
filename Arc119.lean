module
public import Grid119

@[expose] public section

/-! Choose the representative angle in (−π, π], keeping the grid
point at π when the grid size is even. -/
noncomputable section
namespace PaperB.Overlap107
open Real
variable {m : ℕ}

def arc119 {m : ℕ} (i : Fin m) : ℝ :=
  if 2*i.val ≤ m then 2*Real.pi*(i.val:ℝ)/m else 2*Real.pi*(i.val:ℝ)/m - 2*Real.pi

theorem arc_root119 (i : Fin m) :
    Complex.exp (arc119 i * Complex.I) = root119 m i := by
  have he : Complex.exp (((2*Real.pi*(i.val:ℝ)/m:ℝ):ℂ)*Complex.I) = root119 m i := by
    unfold root119
    congr 1
    push_cast
    ring
  unfold arc119
  split
  · exact he
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,he,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,div_one]

theorem arc_abs119 (i : Fin m) :
    |arc119 i| = 2*Real.pi*(min i.val (m-i.val) : ℕ)/m := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt i.isLt)
  unfold arc119
  split
  · rw [min_eq_left (by omega),abs_of_nonneg (by positivity)]
  have hi : 2*Real.pi*(i.val:ℝ)/m ≤ 2*Real.pi :=
    (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) (by positivity))
  rw [min_eq_right (by omega),Nat.cast_sub i.isLt.le,abs_of_nonpos (sub_nonpos.mpr hi)]
  field_simp
  ring

theorem arc_le119 (i : Fin m) : |arc119 i| ≤ Real.pi := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt i.isLt)
  have h : 2*((min i.val (m-i.val):ℕ):ℝ) ≤ m := by
    exact_mod_cast (show 2*min i.val (m-i.val) ≤ m by omega)
  rw [arc_abs119,div_le_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.arc_root119
#print axioms PaperB.Overlap107.arc_abs119
#print axioms PaperB.Overlap107.arc_le119
