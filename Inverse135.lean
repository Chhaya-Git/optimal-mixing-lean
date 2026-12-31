module
public import Main134

@[expose] public section

/-! The geometric inverse and its logarithmic derivative, using only scalar sums of entries. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Matrix Filter
variable {B : Type} [Fintype B] [DecidableEq B] {A : Matrix B B ℝ}


def decays135 (A : Matrix B B ℝ) :=
  ∀ i j, Summable (fun n : ℕ => |(A^n) i j|)

def seriesMatrix135 (A : Matrix B B ℝ) :=
  Matrix.of fun i j => ∑' n : ℕ, (A^n) i j

theorem inverse135 (h : decays135 A) : (1 - A) * seriesMatrix135 A = 1 := by
  rw [sub_mul,one_mul]
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply]
  have hs : HasSum (fun n : ℕ => (A^(n+1)) i j)
      (∑ k, A i k * seriesMatrix135 A k j) := by
    simp_rw [pow_succ',Matrix.mul_apply]
    exact hasSum_sum fun k _ => ((summable_abs_iff.mp (h k j)).hasSum.mul_left (A i k))
  have he := (summable_abs_iff.mp (h i j)).tsum_eq_zero_add
  rw [pow_zero,hs.tsum_eq] at he
  exact sub_eq_iff_eq_add.mpr he

theorem scale_decay135 (h : decays135 A) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    decays135 (s • A) := by
  intro i j
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (h i j)
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg hs.1 _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.inverse135
#print axioms PaperB.Overlap107.scale_decay135
