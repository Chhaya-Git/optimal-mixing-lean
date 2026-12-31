module
public import Damp55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

/-! The joint mass of a sample and its copy with one grandchild
block independently refreshed. The mass need not sum to one. -/
structure Refresh (μ c B : Ω → ℝ) (r : ℝ) where
  J : Ω → Ω → ℝ
  pos : ∀ i j, 0 ≤ J i j
  col : ∀ j, ∑ i, J i j = μ j
  fresh : ∀ i, ∑ j, J i j * c j = μ i*r
  close : ∀ i j, J i j ≠ 0 → B j ≤ B i + 1
  range : ∀ i, 0 ≤ c i ∧ c i ≤ 1

variable {c B : Ω → ℝ} {r : ℝ}

def cost (A : Refresh μ c B r) (F : Ω → ℝ) :=
    ∑ i, ∑ j, A.J i j * (F i - F j)^2

lemma cost_nn (A : Refresh μ c B r) (F : Ω → ℝ) : 0 ≤ cost A F :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (A.pos i j) (sq_nonneg _)

lemma one {b t x : ℝ} (hb : 0 ≤ b) (ht : t ≤ b + 1) (hx : 0 ≤ x) (hu : x ≤ 1)
    (f g : ℝ) : x * (damp b * f^2) ≤ 4 * (x * (damp t * g^2)) + 2 * (f-g)^2 := by
  have h := mul_le_mul_of_nonneg_left (show f^2 ≤ 2*g^2 + 2*(f-g)^2 by
    nlinarith only [sq_nonneg (f-2*g)]) (mul_nonneg hx (positive b).le)
  have e := mul_le_mul_of_nonneg_right (compare ht) (mul_nonneg hx (sq_nonneg g))
  have q := mul_le_mul_of_nonneg_right (show x * damp b ≤ 1 from (mul_le_of_le_one_left (positive b).le hu).trans (small hb))
    (sq_nonneg (f-g))
  linarith only [h,e,q]

lemma redraw (hB : ∀ i, 0 ≤ B i) (A : Refresh μ c B r) (F : Ω → ℝ) :
    r * mean μ (fun i => damp (B i)*F i^2) ≤
      4 * mean μ (fun j => c j * (damp (B j)*F j^2)) + 2 * cost A F := by
  have e : r * mean μ (fun i => damp (B i)*F i^2) =
      ∑ i, ∑ j, A.J i j * (c j * (damp (B i)*F i^2)) := by
    unfold mean
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc (A.J i _),← sum_mul,A.fresh]
    ring
  have g : 4 * mean μ (fun j => c j * (damp (B j)*F j^2)) =
      ∑ i, ∑ j, A.J i j * (4 * (c j * (damp (B j)*F j^2))) := by
    unfold mean
    rw [mul_sum,sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul,A.col]
    ring
  rw [e,g,cost]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases v : A.J i j = 0
  · simp [v]
  have s := one (hB i) (A.close i j v) (A.range j).1 (A.range j).2 (F i) (F j)
  linarith only [mul_le_mul_of_nonneg_left s (A.pos i j)]
end Rows55
