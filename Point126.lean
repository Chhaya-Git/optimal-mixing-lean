module
public import Pascal126

@[expose] public section

/-! One-coordinate inclusion-exclusion on the event that a count
equals x. Each term is a multiple of a falling factorial. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

def partial126 (x y s : ℕ) : ℝ :=
  ∑ m ∈ range (s+1), ((-1:ℝ)^m / ((x.factorial:ℝ)*m.factorial)) *
    (y.descFactorial (x+m):ℝ)

theorem desc_add126 (y x m : ℕ) :
    y.descFactorial (x+m) = y.descFactorial x * (y-x).descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [←Nat.add_assoc,Nat.descFactorial_succ,Nat.descFactorial_succ,ih,Nat.sub_sub]
    ring

theorem partial_eq126 (x y s : ℕ) :
    partial126 x y s = (y.choose x:ℝ) * alternating126 (y-x) s := by
  rw [partial126,alternating126,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [desc_add126,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem point126 (x y s : ℕ) :
    partial126 x y (2*s+1) ≤ (if y=x then (1:ℝ) else 0) ∧
    (if y=x then (1:ℝ) else 0) ≤ partial126 x y (2*s) := by
  have h : (if y=x then (1:ℝ) else 0) =
      (y.choose x:ℝ) * (if y-x=0 then 1 else 0) := by
    rcases lt_trichotomy y x with h|rfl|h
    · simp [Nat.choose_eq_zero_of_lt h,h.ne]
    · simp
    simp [h.ne',show y-x ≠ 0 by omega]
  rw [partial_eq126,partial_eq126,h]
  exact ⟨mul_le_mul_of_nonneg_left (scalar126 (y-x) s).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (scalar126 (y-x) s).2 (Nat.cast_nonneg _)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.desc_add126
#print axioms PaperB.Overlap107.partial_eq126
#print axioms PaperB.Overlap107.point126
