module
public import Triangle40

@[expose] public section

namespace PaperB.Redraw93
open Finset Real

/-- The exponential lies below its chord between 0 and -c. -/
private theorem chord (c x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1-exp (-c))*x ≤ 1-exp (-c*x) := by
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (c*x)) (exp_pos (-c*x)).le
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (c*x-c)) (exp_pos (-c*x)).le
  rw [← exp_add, show -c*x + c*x = 0 by ring, exp_zero] at h₁
  rw [← exp_add, show -c*x + (c*x-c) = -c by ring] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left h₂ hx]

/-- A uniform lower bound on each label's absence probability yields
a lower bound on the probability that at least one label is absent. -/
theorem hit {C : Type*} [Fintype C] (qs : List (Coupon.Draw C)) (S : Finset C)
    {c ℓ : ℝ} (hc : 0 < c) (hl : 0 < ℓ) (h : ∀ i ∈ S, c/ℓ ≤ Coupon.miss qs i) :
    (1-exp (-c))*min ((S.card:ℝ)/ℓ) 1 ≤ 1 - Coupon.run (Coupon.small 0) qs S := by
  let x := min ((S.card:ℝ)/ℓ) 1
  have hx : 0 ≤ x := le_min (by positivity) zero_le_one
  have hsmall : Coupon.small 0 = (fun A : Finset C => (1-(1:ℝ))^A.card) := by
    funext A
    by_cases he : A.card = 0
    · simp [Coupon.small, he]
    · have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
      simp [Coupon.small, not_le.mpr hp, zero_pow he]
  apply (chord c x hx (min_le_right _ _)).trans
  apply sub_le_sub_left
  rw [hsmall]
  apply (Coupon.product_bound zero_le_one le_rfl qs S).trans
  calc
    _ ≤ ∏ _i ∈ S, exp (-(c/ℓ)) := by
      apply prod_le_prod₀
      · intro i _
        rw [one_mul]
        exact sub_nonneg.mpr (Coupon.bounds qs i).2
      · intro i hi
        rw [one_mul]
        linarith only [h i hi, add_one_le_exp (-(c/ℓ))]
    _ = exp (-c*((S.card:ℝ)/ℓ)) := by
      rw [prod_const, ← exp_nat_mul]
      congr 1
      ring
    _ ≤ exp (-c*x) := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hc.le))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.hit
