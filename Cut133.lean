module
public import Main132

@[expose] public section

/-! Continuous cutoff in the squared symmetric coordinate and deterministic estimates for it. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {B : Type} [Fintype B]

def energy133 (y : B → ℝ) := ∑ b, (y b)^2/4

def cut133 (L z : ℝ) := max 0 (min 1 (L + 1 - z))

def test133 (L : ℝ) (y : B → ℝ) := exp (energy133 y) * cut133 L (energy133 y)

theorem cut_bounds133 (L z : ℝ) : 0 ≤ cut133 L z ∧ cut133 L z ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem cut_one133 {L z : ℝ} (h : z ≤ L) : cut133 L z = 1 := by
  unfold cut133
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem cut_zero133 {L z : ℝ} (h : L+1 ≤ z) : cut133 L z = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem test_bound133 (L : ℝ) (y : B → ℝ) : 0 ≤ test133 L y ∧ test133 L y ≤ exp (L+1) := by
  refine ⟨mul_nonneg (exp_pos _).le (cut_bounds133 _ _).1,?_⟩
  unfold test133
  rcases le_total (L+1) (energy133 y) with h|h
  · rw [cut_zero133 h,mul_zero]; exact (exp_pos _).le
  exact (mul_le_of_le_one_right (exp_pos _).le (cut_bounds133 _ _).2).trans (exp_le_exp.mpr h)

theorem test_continuous133 (L : ℝ) : Continuous (test133 (B:=B) L) := by
  unfold test133 cut133 energy133
  fun_prop

theorem cut_comp133 {a x y b η : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : 0 ≤ x)
    (hy : |x - y| ≤ η * x) (hb : b ≤ a*x) :
    |x - a*y| ≤ η*x + (x - b) := by
  have h := mul_le_of_le_one_left (abs_nonneg (x-y)) ha'
  have he : |a*(x-y)| ≤ η*x := by rw [abs_mul,abs_of_nonneg ha]; exact h.trans hy
  rw [abs_le] at he ⊢
  have hb' := mul_le_of_le_one_left hx ha'
  constructor <;> linarith

end PaperB.Overlap107
#print axioms PaperB.Overlap107.test_continuous133
#print axioms PaperB.Overlap107.test_bound133
#print axioms PaperB.Overlap107.cut_comp133
