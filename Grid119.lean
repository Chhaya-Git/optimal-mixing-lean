module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-! A finite Fourier grid detects exact equality for integer
frequencies strictly smaller in absolute value than the grid size. -/
noncomputable section
namespace PaperB.Overlap107
open Complex Finset
set_option maxHeartbeats 1400000
variable {m : ℕ}

def root119 (m : ℕ) (a : Fin m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * a.val / m)

theorem root_norm119 (a : Fin m) : ‖root119 m a‖ = 1 := by
  have he : root119 m a =
      Complex.exp (((2*Real.pi*a.val/m:ℝ):ℂ)*Complex.I) := by
    unfold root119
    congr 1
    push_cast
    ring
  rw [he,Complex.norm_exp_ofReal_mul_I]

theorem orthogonal119 (hm : 0 < m) (k : ℤ) (hk : |k| < (m:ℤ)) :
    (∑ a : Fin m, root119 m a ^ k) = if k = 0 then (m:ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hn : z^k ≠ 1 := by
    intro he
    have hd := (hz.zpow_eq_one_iff_dvd k).mp he
    exact h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_natCast]
      exact Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using hk)))
  have hcomm (n : ℕ) : (z^k)^n = (z^n)^k := by
    unfold z
    rw [←Complex.exp_int_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_int_mul]
    congr 1
    ring
  have hr (a : Fin m) : root119 m a ^ k = (z^k)^a.val := by
    rw [hcomm]
    unfold root119 z
    rw [←Complex.exp_nat_mul]
    congr 2
    ring
  simp_rw [hr]
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq hn,hcomm,hz.pow_eq_one,one_zpow,
    sub_self,zero_div,ite_eq_right h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.root_norm119
#print axioms PaperB.Overlap107.orthogonal119
