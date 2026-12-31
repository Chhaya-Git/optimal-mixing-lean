module
public import Thinning84
public import Coverage84
public import Blank84

@[expose] public section

/-! The exact slope for coverage with a blank outcome, before asymptotic estimates. -/
noncomputable section
namespace PaperB.Draw84
open PaperB.Coverage84

/-- After the first ordinary draw, one required name has already appeared. -/
theorem p_succ_cover (j k : ℕ) :
    p (j+1) (k+1) = cover (1/((k:ℝ)+1)) j k := by
  unfold p
  push_cast
  have h : ((k:ℝ)+1)*(1/((k:ℝ)+1)) = 1 := by field_simp
  rw [cover, h, sub_self, zero_mul, one_mul, zero_add]

/-- One guaranteed draw leaves just k names to collect in n optional draws. -/
theorem binE_p_succ (n k : ℕ) (z : ℝ) :
    binE n (fun j => p (j+1) (k+1)) z = cover (z/((k:ℝ)+1)) n k := by
  have h := (thin_eq_binE (1-z) (fun i => cover (1/((k:ℝ)+1)) i k) n 0).symm.trans
    (thin_cover (1-z) (1/((k:ℝ)+1)) n k)
  simpa only [p_succ_cover, zero_add, sub_sub_cancel, mul_one_div] using h

/-- The normalized derivative is the mass of covering the first k names while
missing the last. This identity is polynomial and valid for every z. -/
theorem binE_p_diff (n k : ℕ) (z : ℝ) :
    binE n (fun j => p (j+1) (k+1) - p j (k+1)) z =
      cover (z/((k:ℝ)+1)) n k - cover (z/((k:ℝ)+1)) n (k+1) := by
  rw [binE_sub n (fun j => p (j+1) (k+1)) (fun j => p j (k+1)), binE_p_succ,
    binE_p_eq_cover, Nat.cast_add, Nat.cast_one]

/-- The exact slope quotient. At zero denominator this is only an identity of
Lean's total divisions. The next theorem states the analytic version. -/
theorem logSlope_p (n k : ℕ) (z : ℝ) :
    logSlope n (fun j => p j (k+1)) z =
      ((n:ℝ)+1) * (cover (z/((k:ℝ)+1)) n k - cover (z/((k:ℝ)+1)) n (k+1)) /
        cover (z/((k:ℝ)+1)) (n+1) (k+1) := by
  rw [logSlope_eq, ← binE_succ n (fun j => p j (k+1)) z, binE_p_eq_cover (n+1)]
  rw [← binE_sub, binE_p_diff, Nat.cast_add, Nat.cast_one]

/-- Wherever coverage is positive, the same quotient is the derivative of its logarithm
with respect to the probability of a nonblank draw. -/
theorem hasDerivAt_log_cover (n k : ℕ) (z : ℝ)
    (hz : 0 < cover (z/((k:ℝ)+1)) (n+1) (k+1)) :
    HasDerivAt (fun t => Real.log (cover (t/((k:ℝ)+1)) (n+1) (k+1)))
      (((n:ℝ)+1) * (cover (z/((k:ℝ)+1)) n k - cover (z/((k:ℝ)+1)) n (k+1)) /
        cover (z/((k:ℝ)+1)) (n+1) (k+1)) z := by
  have hb : 0 < binE (n+1) (fun j => p j (k+1)) z := by
    rw [binE_p_eq_cover, Nat.cast_add, Nat.cast_one]
    exact hz
  simpa only [logSlope_p, binE_p_eq_cover, Nat.cast_add, Nat.cast_one] using
    (hasDerivAt_logBinE n (fun j => p j (k+1)) hb)

end PaperB.Draw84

#print axioms PaperB.Draw84.binE_p_diff
#print axioms PaperB.Draw84.logSlope_p
#print axioms PaperB.Draw84.hasDerivAt_log_cover
