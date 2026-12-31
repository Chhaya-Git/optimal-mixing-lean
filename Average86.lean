module
public import Mixed86

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Finset

/-- Opposite ordering of two functions makes their covariance nonpositive. -/
theorem cover_cov {α : Type*} [Fintype α] [Nonempty α] (p f : α → ℝ)
    {x : ℝ} (he : (Fintype.card α : ℝ) * x = ∑ i, p i)
    (h : ∀ i j, p i ≤ p j → f j ≤ f i) :
    ∑ i, p i * f i ≤ ∑ i, x * f i := by
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (∑ i, ∑ j, (p i - p j) * (f i - f j)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    rcases le_total (p i) (p j) with hij | hji
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hij) (sub_nonneg.mpr (h i j hij))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hji) (sub_nonpos.mpr (h j i hji))
  simp only [mul_sub, sub_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, ← he] at hc
  rw [← Finset.mul_sum]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hc]

end PaperB.Draw84
#print axioms PaperB.Draw84.cover_cov
