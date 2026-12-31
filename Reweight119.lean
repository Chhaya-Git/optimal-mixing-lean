module
public import Gibbs107

@[expose] public section

/-! A change of measure of logarithmic oscillation at most log 2 preserves at least half of each atom. Only the support matters. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {A : Type} [Fintype A] {μ : A → ℝ}

def partition119 (μ T : A → ℝ) := ∑ a, μ a * exp (T a)
def tilt119 (μ T : A → ℝ) (a : A) := μ a * exp (T a) / partition119 μ T

theorem partition_pos119 (h : Law μ) (T : A → ℝ) : 0 < partition119 μ T :=
  positive_sum h (fun _ => mul_nonneg (h.nn _) (exp_pos _).le)
    (fun _ ha => mul_pos ha (exp_pos _))

theorem tilted119 (h : Law μ) (T : A → ℝ) :
    Law (tilt119 μ T) ∧ ∀ a, 0 < tilt119 μ T a ↔ 0 < μ a := by
  have hz := partition_pos119 h T
  refine ⟨⟨fun _ => div_nonneg (mul_nonneg (h.nn _) (exp_pos _).le) hz.le,?_⟩,?_⟩
  · unfold tilt119
    rw [←sum_div]
    exact div_self hz.ne'
  intro a
  unfold tilt119
  rw [lt_div_iff₀ hz,zero_mul]
  exact ⟨fun ha => pos_of_mul_pos_left ha (exp_pos _).le,fun ha => mul_pos ha (exp_pos _)⟩

theorem retained119 (h : Law μ) {T : A → ℝ}
    (ho : ∀ a b, 0 < μ a → 0 < μ b → T a - T b ≤ log 2) (b : A) :
    μ b ≤ 2 * tilt119 μ T b := by
  rcases (h.nn b).eq_or_lt with hb|hb
  · rw [←hb]
    exact mul_nonneg (by norm_num) ((tilted119 h T).1.nn _)
  have hu : partition119 μ T ≤ 2 * exp (T b) := by
    calc
      _ ≤ ∑ a, μ a * (2*exp (T b)) := by
        refine sum_le_sum fun a _ => ?_
        rcases (h.nn a).eq_or_lt with ha|ha
        · rw [←ha,zero_mul,zero_mul]
        apply mul_le_mul_of_nonneg_left _ ha.le
        have H := exp_le_exp.mpr (sub_le_iff_le_add.mp (ho a b ha hb))
        rwa [exp_add,exp_log (by norm_num : (0:ℝ) < 2)] at H
      _ = _ := by rw [←sum_mul,h.total,one_mul]
  rw [tilt119,←mul_div_assoc,le_div_iff₀ (partition_pos119 h T)]
  exact (mul_le_mul_of_nonneg_left hu hb.le).trans_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.partition_pos119
#print axioms PaperB.Overlap107.tilted119
#print axioms PaperB.Overlap107.retained119
