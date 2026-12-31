module
public import Cube55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

namespace Cube
variable {S : Finset V} {x : V} (a : V → ℝ) (F : Finset V → ℝ)

omit [Fintype V] in
lemma normalization (ha : ∀ x, 0 ≤ a x) (S : Finset V) : 1 ≤ Z a S := by
  induction S using Finset.induction_on with
  | empty => simp [Z,avg,mass]
  | @insert x S h ih =>
    rw [size _ h]
    exact one_le_mul_of_one_le_of_one_le (by linarith [ha x]) ih

omit [Fintype V] in
lemma squared (ha : ∀ x, 0 ≤ a x) (S : Finset V) :
    avg a F S ^ 2 ≤ Z a S * avg a (fun I => F I ^ 2) S := by
  let f := fun I => √(mass a I)
  have h : ∀ I, f I ^ 2 = mass a I := fun I => Real.sq_sqrt (nn a ha I)
  have e := sum_mul_sq_le_sq_mul_sq S.powerset f (fun I => f I * F I)
  simp_rw [mul_pow,← mul_assoc,← sq,h] at e
  simpa only [Z,avg,mul_one] using e

omit [Fintype V] in
lemma form_nn (ha : ∀ x, 0 ≤ a x) (S : Finset V) : 0 ≤ D a F S :=
  sum_nonneg fun I _ => mul_nonneg (nn a ha I) (sum_nonneg fun v _ =>
    mul_nonneg (ha v) (sq_nonneg _))

omit [Fintype V] in
theorem variance (ha : ∀ x, 0 ≤ a x) (S : Finset V) :
    var a F S ≤ Z a S * D a F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [var,Z,D,avg,mass,sq]
  | @insert x S h ih =>
    rw [second _ _ h,size _ h,deriv _ _ h]
    let R := fun I => F I - plus F x I
    have t := squared a R ha S
    have he : avg a R S = avg a F S - avg a (plus F x) S := by
      simp only [avg,R,mul_sub,sum_sub_distrib]
    rw [he] at t
    have u := mul_le_mul_of_nonneg_left (add_le_add (ih F)
      (mul_le_mul_of_nonneg_left (ih (plus F x)) (ha x))) (by linarith [ha x] : 0 ≤ 1+a x)
    have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (ha x))
      (by linarith [ha x] : 0 ≤ 1+a x)
    have k := mul_nonneg (sq_nonneg (a x)) (sq_nonneg (avg a F S - avg a (plus F x) S))
    unfold R at g
    linarith only [u,g,k]

#print axioms variance
end Cube
end Rows55
