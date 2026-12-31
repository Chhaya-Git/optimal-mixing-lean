module
public import Kernel131

@[expose] public section

/-! Pass a uniform pointwise approximation through a finite weighted sum.
The exceptional set may include additional indices outside the sum. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset

theorem sum131 {A : Type} (s t : Finset A) (w f : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    {B η L : ℝ} (he : 0 ≤ η) (hl : 0 ≤ L)
    (hg : ∀ a ∈ s, a ∉ t → |f a - B*w a| ≤ η*w a)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ L*w a) :
    |(∑ a ∈ s, f a) - B| ≤ η + (L + |B|) * ∑ a ∈ t, w a := by
  calc
    _ = |∑ a ∈ s, (f a - B*w a)| := by rw [sum_sub_distrib,←mul_sum,hs,mul_one]
    _ ≤ ∑ a ∈ s, |f a - B*w a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ s, (η*w a + (L+|B|)*(if a ∈ t then w a else 0)) := by
      refine sum_le_sum fun a ha => ?_
      by_cases ht : a ∈ t
      · rw [ite_eq_left ht]
        refine (abs_sub _ _).trans ((le_add_of_nonneg_left (mul_nonneg he (hw a))).trans' ?_)
        rw [abs_of_nonneg (hf a ha).1,abs_mul,abs_of_nonneg (hw a),add_mul]
        exact add_le_add_left (hf a ha).2 _
      simpa only [ite_eq_right ht,mul_zero,add_zero] using hg a ha ht
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,hs,mul_one,←sum_filter]
      have hst : (s.filter fun a => a ∈ t) ⊆ t := fun a ha => (mem_filter.mp ha).2
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hst fun a _ _ => hw a) (by positivity)) _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sum131
