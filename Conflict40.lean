module
public import Lower40

@[expose] public section

/-! Conflict of two independent predictions, and the cost in relative
entropy of removing large probabilities. All laws are finite. -/
open Finset Real
open scoped Classical
noncomputable section
namespace PaperB.Conflict

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h] using hy
  have h' := hs h
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h' h)) h.le
  rw [log_div h'.ne' h.ne', mul_sub x (y / x), mul_div_cancel₀ _ h.ne', mul_one] at hl
  rw [log_div h.ne' h'.ne']
  linarith

variable {I : Type*} [Fintype I]

/-- A joint law with zero diagonal costs at least the probability
of a collision under the product of its marginal laws. -/
theorem forbidden (p : I → I → ℝ) (a b : I → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∑ i, ∑ j, p i j = 1)
    (ha : ∀ i, ∑ j, p i j = a i) (hb : ∀ j, ∑ i, p i j = b j)
    (hz : ∀ i, p i i = 0) :
    (∑ i, a i * b i) ≤ ∑ i, ∑ j, p i j * log (p i j / (a i * b j)) := by
  have he (i j : I) : p i j - a i * b j + (if i = j then a i * b j else 0) ≤
      p i j * log (p i j / (a i * b j)) := by
    by_cases hij : i = j
    · subst j
      simp [hz]
    simp only [hij, ↓reduceIte, add_zero]
    have ai : p i j ≤ a i := by
      rw [← ha]
      exact single_le_sum (f := p i) (fun k _ ↦ hp i k) (mem_univ _)
    have bj : p i j ≤ b j := by
      rw [← hb]
      exact single_le_sum (f := fun k ↦ p k j) (fun k _ ↦ hp k j) (mem_univ _)
    exact tangent (hp i j) (mul_nonneg ((hp i j).trans ai) ((hp i j).trans bj))
      (fun h ↦ mul_pos (h.trans_le ai) (h.trans_le bj))
  have ht := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ he i j
  have h1 : ∑ i, a i = 1 := by simp_rw [← ha]; exact hs
  have h2 : ∑ j, b j = 1 := by simp_rw [← hb]; rw [sum_comm, hs]
  simpa only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ,
    ↓reduceIte, h1, h2, hs, mul_one, sub_self, zero_add] using ht

/-- The variational step for a single atom, allowing zero probability. -/
lemma scalar {p a B L : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (h : exp L ≤ a * B * L) :
    L * (p - min p B) ≤ p * log (p / a⁻¹) - p + a⁻¹ := by
  rcases le_total p B with hle | hle
  · rw [min_eq_left hle]
    linarith [tangent hp (inv_pos.mpr ha).le (fun _ ↦ inv_pos.mpr ha)]
  rw [min_eq_right hle]
  have hq := mul_pos (inv_pos.mpr ha) (exp_pos L)
  have hg := tangent hp hq.le (fun _ ↦ hq)
  have he : a⁻¹ * exp L ≤ B * L := by
    rw [← div_eq_inv_mul, div_le_iff₀ ha]
    linarith
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0] at *
    linarith [inv_pos.mpr ha]
  rw [log_div h0.ne' hq.ne', log_mul (inv_pos.mpr ha).ne' (exp_pos L).ne', log_exp] at hg
  rw [log_div h0.ne' (inv_pos.mpr ha).ne']
  linarith [inv_pos.mpr ha]

theorem clip (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {B L : ℝ} (h : exp L ≤ (Fintype.card I : ℝ) * B * L) :
    L * (1 - ∑ i, min (p i) B) ≤ ∑ i, p i * log (p i / (Fintype.card I : ℝ)⁻¹) := by
  have ha : 0 < (Fintype.card I : ℝ) := by
    by_contra! hn
    have hz : Fintype.card I = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    rw [hz, Nat.cast_zero, zero_mul, zero_mul] at h
    exact (exp_pos _).not_ge h
  have ht := sum_le_sum (s := univ) fun i _ ↦ scalar (hp i) ha h
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, hs,
    sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ ha.ne', sub_add_cancel] at ht
  exact ht

end PaperB.Conflict
