module
public import Inverse135

@[expose] public section

/-! The scalar trace series is the trace of the inverse multiplied by the original matrix. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Matrix Filter
variable {B : Type} [Fintype B] [DecidableEq B] {A : Matrix B B ℝ}


def coefficients135 (A : Matrix B B ℝ) (n : ℕ) := (A^(n+1)).trace

theorem diagonal135 (h : decays135 A) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (i : B) :
    HasSum (fun n : ℕ => (A^(n+1)) i i * s^n)
      ((seriesMatrix135 (s • A) * A) i i) := by
  have hx := scale_decay135 h hs
  simp_rw [pow_succ,Matrix.mul_apply,sum_mul]
  refine hasSum_sum fun j _ => ?_
  have he := (summable_abs_iff.mp (hx i j)).hasSum.mul_right (A j i)
  refine he.congr_fun ?_
  intro n
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul]
  ring

theorem trace_series135 (h : decays135 A) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => coefficients135 A n * s^n)
      ((seriesMatrix135 (s • A) * A).trace) := by
  simp only [coefficients135,Matrix.trace,Matrix.diag_apply,sum_mul]
  exact hasSum_sum fun i _ => diagonal135 h hs i

theorem summable_trace135 (h : decays135 A) :
    Summable (fun n => |coefficients135 A n|) := by
  have ht := trace_series135 h (s:=1) ⟨zero_le_one,le_rfl⟩
  apply summable_abs_iff.mpr
  simpa only [one_pow,mul_one] using ht.summable

end PaperB.Overlap107
#print axioms PaperB.Overlap107.diagonal135
#print axioms PaperB.Overlap107.trace_series135
#print axioms PaperB.Overlap107.summable_trace135
