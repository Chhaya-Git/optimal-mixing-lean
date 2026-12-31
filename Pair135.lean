module
public import Powers135
public import Series135

@[expose] public section

/-! The trace of an interaction power factors as the square of the
single-cycle bias, with the branching factor attached. -/
noncomputable section
open scoped Classical Kronecker
namespace PaperB.Overlap107
open Matrix
set_option maxHeartbeats 1700000

def interaction135 (d q : ℕ) :=
  let S := kernel134 q (theta116 d (q-1))
  ((d:ℝ)-1) • (S ⊗ₖ S)

theorem interaction_pow135 (d q n : ℕ) :
    (interaction135 d q)^n = ((d:ℝ)-1)^n •
      (((kernel134 q (theta116 d (q-1)))^n) ⊗ₖ ((kernel134 q (theta116 d (q-1)))^n)) := by
  let S := kernel134 q (theta116 d (q-1))
  have h : (S ⊗ₖ S)^n = (S^n) ⊗ₖ (S^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.one_kronecker_one]
    | succ n ih => rw [pow_succ,ih,← Matrix.mul_kronecker_mul,pow_succ]
  change (((d:ℝ)-1) • (S ⊗ₖ S))^n = ((d:ℝ)-1)^n • ((S^n) ⊗ₖ (S^n))
  rw [smul_pow,h]

theorem interaction_trace135 (d q n : ℕ) (hq : 2 ≤ q) :
    ((interaction135 d q)^(n+1)).trace =
      ((d:ℝ)-1)^(n+1) * (biases125 d q n)^2 := by
  rw [interaction_pow135,Matrix.trace_smul,Matrix.trace_kronecker,smul_eq_mul,
    kernel_trace135 hq _ (Nat.succ_pos n),sq,biases125]

theorem pair_value135 (d q : ℕ) (hq : 2 ≤ q) :
    Real.exp (primitive135 (fun n : ℕ => ((interaction135 d q)^(n+1)).trace) 1) =
      full125 (means125 d) (biases125 d q)^2 := by
  rw [primitive135,full125,sq,← Real.exp_add,←two_mul,←tsum_mul_left]
  refine congrArg Real.exp (tsum_congr fun n => ?_)
  rw [interaction_trace135 d q n hq,means125,cycleMean116,Nat.cast_add,Nat.cast_one,
    one_pow,mul_one]
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.interaction_pow135
#print axioms PaperB.Overlap107.interaction_trace135
#print axioms PaperB.Overlap107.pair_value135
