module
public import Single87
public import Weight87

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Finset Real
variable {α : Type*} [DecidableEq α]

/-- N counts all draws, M counts draws marked flexible. The two outcomes
on letter i have probabilities p i - u i and u i respectively. -/
def marked [Fintype α] (p u : α → ℝ) :
    ℕ → ((α → ℕ) → (α → ℕ) → ℝ) → (α → ℕ) → (α → ℕ) → ℝ
  | 0, f, N, M => f N M
  | d+1, f, N, M => ∑ i, ((p i - u i) * marked p u d f (addLetter N i) M +
                            u i * marked p u d f (addLetter N i) (addLetter M i))

/-- At unseen names use the average penalty. At previously seen names, the
flag that matters if the final count is one is already known. -/
def penalty (p u : α → ℝ) (N M : α → ℕ) (i : α) :=
  if N i = 0 then loss (u i) (p i)
  else if M i = 1 then 1 - exp (-1) else 0

def flagged (R : Finset α) (N M : α → ℕ) :=
  otherWeight (fun i => if M i = 1 then 1 - exp (-1) else 0) R N

private theorem agree_off (R : Finset α) (i : α) (C : α → ℕ)
    {a b : α → ℝ} (hab : ∀ j, j ≠ i → a j = b j) :
    otherWeight a (R.erase i) C = otherWeight b (R.erase i) C := by
  apply prod_congr rfl
  intro j hj
  rw [hab j (mem_erase.mp hj).1]

private theorem insert_one_flag {p u : α → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, u i ≤ p i) (R : Finset α) (N M : α → ℕ) (hm : M ≤ N)
    (i : α) (C : α → ℕ) (hC : addLetter N i ≤ C) :
    (p i - u i) * otherWeight (penalty p u (addLetter N i) M) R C +
      u i * otherWeight (penalty p u (addLetter N i) (addLetter M i)) R C =
      p i * otherWeight (penalty p u N M) R C := by
  have eq1 : ∀ j, j ≠ i →
      penalty p u (addLetter N i) M j = penalty p u N M j := by
    intro j hj
    simp only [penalty, addLetter_ne N hj.symm]
  have eq2 : ∀ j, j ≠ i →
      penalty p u (addLetter N i) (addLetter M i) j = penalty p u N M j := by
    intro j hj
    simp only [penalty, addLetter_ne N hj.symm, addLetter_ne M hj.symm]
  have h1 := agree_off R i C eq1
  have h2 := agree_off R i C eq2
  by_cases hi : i ∈ R
  · rw [factor_insertion _ R i hi C, factor_insertion _ R i hi C,
        factor_insertion _ R i hi C, h1, h2]
    have ht : addLetter N i i ≤ C i := hC i
    rw [addLetter_self] at ht
    by_cases hc : C i = 1
    · have hn : N i = 0 := by rw [hc] at ht; exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
      have hmi : M i = 0 := Nat.eq_zero_of_le_zero ((hm i).trans hn.le)
      simp [penalty, addLetter_self, hn, hmi, hc]
      linear_combination (otherWeight (penalty p u N M) (R.erase i) C) *
        loss_cancel (hu i) (hv i)
    · simp only [hc, ite_false, mul_zero, sub_zero]
      ring
  · rw [erase_eq_of_notMem hi] at h1 h2
    rw [h1, h2]
    ring

private theorem future_linear [Fintype α] (p : α → ℝ) (a b c : ℝ)
    (F G H : (α → ℕ) → ℝ) (d : ℕ) (N : α → ℕ)
    (h : ∀ C, N ≤ C → a * F C + b * G C = c * H C) :
    a * expect p d F N + b * expect p d G N = c * expect p d H N := by
  induction d generalizing N with
  | zero => exact h N le_rfl
  | succ d ih =>
    simp only [expect, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi := ih (addLetter N i) (fun C hc => h C (le_trans (le_addLetter N i) hc))
    linear_combination p i * hi

/-- Average the flexible flags, keeping the joint law of counts exact. -/
theorem integrate_flags [Fintype α] {p u : α → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, u i ≤ p i) (R : Finset α) (d : ℕ) (N M : α → ℕ) (hm : M ≤ N) :
    marked p u d (flagged R) N M =
      expect p d (otherWeight (penalty p u N M) R) N := by
  induction d generalizing N M with
  | zero =>
    simp only [marked, expect, flagged, otherWeight]
    apply prod_congr rfl
    intro i _
    by_cases hi : N i = 0
    · simp [weight, hi]
    · simp [penalty, hi]
  | succ d ih =>
    rw [marked, expect]
    apply sum_congr rfl
    intro i _
    have hmi : addLetter M i ≤ addLetter N i := by
      intro j
      by_cases hj : i = j
      · subst j; rw [addLetter_self, addLetter_self]; exact Nat.succ_le_succ (hm i)
      · rw [addLetter_ne M hj, addLetter_ne N hj]; exact hm j
    rw [ih _ _ (hm.trans (le_addLetter N i)), ih _ _ hmi]
    exact future_linear p _ _ _ _ _ _ _ _ (insert_one_flag hu hv R N M hm i)

theorem flags_zero [Fintype α] {p u : α → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, u i ≤ p i) (R : Finset α) (d : ℕ) :
    marked p u d (flagged R) 0 0 =
      expect p d (otherWeight (fun i => loss (u i) (p i)) R) 0 :=
  integrate_flags hu hv R d 0 0 le_rfl

end PaperB.Penalty87
#print axioms PaperB.Penalty87.integrate_flags
#print axioms PaperB.Penalty87.flags_zero
