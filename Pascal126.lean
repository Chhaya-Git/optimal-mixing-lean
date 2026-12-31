module
public import Main125

@[expose] public section

/-! Truncated inclusion-exclusion for a nonempty finite set. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {k s : ℕ}


def alternating126 (u s : ℕ) :=
  ∑ m ∈ range (s+1), (-1:ℝ)^m * (u.choose m:ℝ)

theorem pascal126 (u s : ℕ) :
    alternating126 (u+1) s = (-1:ℝ)^s * (u.choose s:ℝ) := by
  induction s with
  | zero => simp [alternating126]
  | succ s ih =>
    rw [alternating126,sum_range_succ,←alternating126,ih,Nat.choose_succ_succ,pow_succ]
    push_cast
    ring

theorem empty126 (s : ℕ) : alternating126 0 s = 1 := by
  induction s with
  | zero => simp [alternating126]
  | succ s ih =>
    rw [alternating126,sum_range_succ,←alternating126,ih,Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem scalar126 (u s : ℕ) :
    alternating126 u (2*s+1) ≤ (if u=0 then 1 else 0) ∧
    (if u=0 then 1 else 0) ≤ alternating126 u (2*s) := by
  cases u with
  | zero => simp [empty126]
  | succ u =>
    have h : (-1:ℝ)^(2*s) = 1 := (even_two_mul s).neg_one_pow
    rw [pascal126,pascal126,pow_succ _ (2*s),h,one_mul,one_mul,neg_one_mul,
      ite_eq_right (Nat.succ_ne_zero _)]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pascal126
#print axioms PaperB.Overlap107.empty126
#print axioms PaperB.Overlap107.scalar126
