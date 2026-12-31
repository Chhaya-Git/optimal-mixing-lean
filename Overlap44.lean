module
public import FlagsEntropy

@[expose] public section

/-! Local entropy for a finite observation. The comparison permits zero weights
and requires no minimum mass for any observed or hidden symbol. -/
noncomputable section
open Finset Real Flags
namespace PaperB.Overlap

variable {I X : Type*} [Fintype I] [Fintype X]

def cost (t u : ℝ) := plog u + t - u - u * log t

lemma cost_nn {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ cost t u :=
  sub_nonneg.mpr (Flags.young_log hu ht.le (fun _ => ht))

lemma expansion (p f : I → ℝ) (hp : ∑ i, p i = 1) (t : ℝ) :
    ∑ i, p i * cost t (f i) = ent p f + cost t (tot p f) := by
  simp only [cost, ent, tot, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← mul_assoc, ← sum_mul, hp, one_mul]
  ring

lemma lower_test {p f : I → ℝ} (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 < t) :
    ent p f ≤ ∑ i, p i * cost t (f i) := by
  rw [expansion p f hp]
  exact le_add_of_nonneg_right (cost_nn ht (sum_nonneg fun i _ => mul_nonneg (hn i) (hf i)))

lemma at_mean (p f : I → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * cost (tot p f) (f i) = ent p f := by
  rw [expansion p f hp]
  unfold cost plog
  ring

lemma zero_mean {p f : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i)
    (hz : tot p f = 0) : ent p f = 0 := by
  have h (i : I) : p i * f i = 0 :=
    le_antisymm ((single_le_sum (f := fun i => p i * f i)
      (fun j _ => mul_nonneg (hn j) (hf j)) (mem_univ i)).trans_eq hz)
      (mul_nonneg (hn i) (hf i))
  simp [ent, hz, plog, ← mul_assoc, h]

/-- Scaled domination of every atom implies the same domination of entropy. -/
theorem dominate {p q f : I → ℝ} {a b : ℝ}
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hq : ∑ i, q i = 1) (hm : ∀ i, 0 ≤ q i)
    (hf : ∀ i, 0 ≤ f i) (ha : 0 ≤ a) (hab : ∀ i, a * p i ≤ b * q i) :
    a * ent p f ≤ b * ent q f := by
  have hj : 0 ≤ tot q f := sum_nonneg fun i _ => mul_nonneg (hm i) (hf i)
  rcases hj.eq_or_lt with he | ht
  · have h₁ : a * tot p f ≤ b * tot q f := by
      simp only [tot, mul_sum, ← mul_assoc]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hab i) (hf i)
    rw [← he, mul_zero] at h₁
    rw [zero_mean hm hf he.symm, mul_zero]
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    have h₂ : tot p f = 0 := le_antisymm (nonpos_of_mul_nonpos_right h₁ h)
      (sum_nonneg fun i _ => mul_nonneg (hn i) (hf i))
    rw [zero_mean hn hf h₂, mul_zero]
  · refine (mul_le_mul_of_nonneg_left (lower_test hp hn hf ht) ha).trans ?_
    rw [← at_mean q f hq, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hab i) (cost_nn ht (hf i))

lemma average {p f : I → ℝ} (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hf : ∀ i, 0 ≤ f i) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (q : X → I → ℝ) (hq : ∀ x, ∑ i, q x i = 1) (hm : ∀ x i, 0 ≤ q x i)
    (hav : ∀ i, ∑ x, u x * q x i = p i) :
    ∑ x, u x * ent (q x) f ≤ ent p f := by
  have hj : 0 ≤ tot p f := sum_nonneg fun i _ => mul_nonneg (hn i) (hf i)
  rcases hj.eq_or_lt with he | ht
  · rw [zero_mean hn hf he.symm]
    refine sum_nonpos fun x _ => ?_
    apply le_trans (dominate (hq x) (hm x) hp hn hf (hu x) (b := 1) ?_)
    · simp [zero_mean hn hf he.symm]
    intro i
    rw [one_mul, ← hav]
    exact single_le_sum (f := fun y => u y * q y i)
      (fun y _ => mul_nonneg (hu y) (hm y i)) (mem_univ x)
  · refine le_trans (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (lower_test (hq x) (hm x) hf ht) (hu x)) ?_
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, hav, at_mean p f hp, le_refl]

/-- p is the prior on record symbols, u the law of the exterior, q the
posterior. k is a common submeasure of the exterior laws given each symbol. -/
theorem sandwich {p f : I → ℝ} (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hf : ∀ i, 0 ≤ f i) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (q : X → I → ℝ) (hq : ∀ x, ∑ i, q x i = 1) (hm : ∀ x i, 0 ≤ q x i)
    (hav : ∀ i, ∑ x, u x * q x i = p i)
    (k : X → ℝ) (hk : ∀ x, 0 ≤ k x) (hsub : ∀ x i, k x * p i ≤ u x * q x i) :
    (∑ x, k x) * ent p f ≤ ∑ x, u x * ent (q x) f ∧
      ∑ x, u x * ent (q x) f ≤ ent p f := by
  constructor
  · rw [sum_mul]
    exact sum_le_sum fun x _ => dominate hp hn (hq x) (hm x) hf (hk x) (hsub x)
  · exact average hp hn hf u hu q hq hm hav

#print axioms sandwich
end PaperB.Overlap
