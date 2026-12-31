module
public import TailT50

@[expose] public section

/-! Lower bound for a truncated exponential. The loss from
truncation is charged to the second argument and summed directly. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace TangentT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

variable {A u : ℝ}

def weight (A a : ℝ) := min (exp (A-a)) 1

lemma range (A a : ℝ) : 0 ≤ weight A a ∧ weight A a ≤ 1 :=
  ⟨le_min (exp_pos _).le zero_le_one,min_le_right _ _⟩

lemma no_loss (h : 2*A+2 ≤ u) : 1+u ≤ exp (u-A) := by
  calc
    _ ≤ 2 * exp (u/2) := by linarith only [Real.add_one_le_exp (u/2)]
    _ ≤ exp 1 * exp (u/2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

lemma truncated (ha : 0 ≤ A) (hb : 0 ≤ b) (hR : 2*A+2 < R) :
    1+R-b - A/(R-2*A-2)*b ≤ exp (R-b-A) := by
  have ht : 0 < R-2*A-2 := by linarith
  by_cases h : 2*A+2 ≤ R-b
  · refine le_trans ?_ (no_loss h)
    linarith only [mul_nonneg (div_nonneg ha ht.le) hb]
  have hd : A ≤ A/(R-2*A-2)*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  linarith only [hd,Real.add_one_le_exp (R-b-A)]

theorem tangent (h : 0 ≤ a) (ha : 0 ≤ A) (hb : 0 ≤ b) (hR : 2*A+2 < R) :
    1+R-(a+b) - A/(R-2*A-2)*b ≤ exp (R-A) * (weight A a * exp (-b)) := by
  unfold weight
  rw [min_def]
  split_ifs
  · rw [← exp_add,← exp_add]
    linarith only [Real.add_one_le_exp (R-A+(A-a + -b)),
      mul_nonneg (div_nonneg ha (by linarith : 0 ≤ R-2*A-2)) hb]
  rw [one_mul,← exp_add,show R-A + -b = R-b-A by ring]
  exact le_trans (by linarith) (truncated ha hb hR)

end TangentT50
#print axioms TangentT50.tangent
