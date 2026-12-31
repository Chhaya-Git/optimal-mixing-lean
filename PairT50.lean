module
public import BitsT50

@[expose] public section

/-! Cauchy–Schwarz for one Bernoulli trial. At most two
coordinates of the product may depend on the outcome. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace PairT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

variable {A : Finset I} {i j : I} {x y : I → ℝ}

lemma same (p : ℝ) (h : ∀ k ∈ A, x k = y k) :
    (∏ k ∈ A, (p * (x k)^2 + (1-p) * (y k)^2)) = (∏ k ∈ A, x k)^2 := by
  rw [← prod_pow]
  refine prod_congr rfl fun k hk => ?_
  rw [← h k hk]
  ring

lemma one (p : ℝ) (h : ∀ k ∈ A, k ≠ i → x k = y k) :
    (∏ k ∈ A, (p * (x k)^2 + (1-p) * (y k)^2)) =
      p * (∏ k ∈ A, x k)^2 + (1-p) * (∏ k ∈ A, y k)^2 := by
  by_cases hi : i ∈ A
  · have he : ∀ k ∈ A.erase i, x k = y k := fun k hk =>
      h k (mem_erase.mp hk).2 (mem_erase.mp hk).1
    rw [← mul_prod_erase A _ hi,← mul_prod_erase A x hi,← mul_prod_erase A y hi,
      same p he,← prod_congr rfl he]
    ring
  have he : ∀ k ∈ A, x k = y k := fun k hk => h k hk (by rintro rfl; exact hi hk)
  rw [same p he,← prod_congr rfl he]
  ring

theorem two (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ k ∈ A, k ≠ i → k ≠ j → x k = y k) :
    (p * (∏ k ∈ A, x k) + (1-p) * (∏ k ∈ A, y k))^2 ≤
      ∏ k ∈ A, (p * (x k)^2 + (1-p) * (y k)^2) := by
  have hpp := mul_nonneg hp (sub_nonneg.mpr hp')
  by_cases hi : i ∈ A
  · have he : ∀ k ∈ A.erase i, k ≠ j → x k = y k := fun k hk =>
      h k (mem_erase.mp hk).2 (mem_erase.mp hk).1
    rw [← mul_prod_erase A x hi,← mul_prod_erase A y hi,← mul_prod_erase A _ hi,one p he]
    linarith only [mul_nonneg hpp (sq_nonneg
      (x i * (∏ k ∈ A.erase i, y k) - y i * (∏ k ∈ A.erase i, x k)))]
  have he : ∀ k ∈ A, k ≠ j → x k = y k := fun k hk => h k hk (by rintro rfl; exact hi hk)
  rw [one p he]
  linarith only [mul_nonneg hpp (sq_nonneg ((∏ k ∈ A, x k) - (∏ k ∈ A, y k)))]

end PairT50
#print axioms PairT50.two
