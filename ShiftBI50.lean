module
public import MeanBI50

@[expose] public section

/-! A conditional exponential moment for the martingale increment. -/
noncomputable section
open scoped Classical
open Finset Real
namespace ShiftBI50
set_option maxHeartbeats 1800000
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {S : Finset (X ≃ Y)} {A : Finset X} {e : X ≃ Y} {x : X} {y z : Y}
    {F : (X ≃ Y) → ℝ} {a b c r u v : ℝ}

open CellBI50 MeanBI50

omit [Fintype X] [Fintype Y] in
lemma reverse (hf : changes F) : changes (-F) := by
  intro e y z
  have ht := hf (flip y z e) z y
  rw [same] at ht
  simp only [Pi.neg_apply]
  linarith

omit [Fintype X] [Fintype Y] in
lemma minus (S : Finset (X ≃ Y)) (F : (X ≃ Y) → ℝ) :
    mean S (-F) = -mean S F := by
  simp [mean,sum_neg_distrib,neg_div]

lemma bound (hr : 0 ≤ r) (hu : r ≤ 1/4) (h₀ : a ≤ b+2) (h₁ : b ≤ a+2) :
    exp (r*(a-b)) ≤ exp (8*r^2)+ r*(a-b) := by
  let u := r*(a-b)
  have h : -2*r ≤ u ∧ u ≤ 2*r := by
    unfold u
    constructor <;> nlinarith
  have hm : u ≤ 1/2 := by linarith [h.2]
  have ht : u^2 ≤ 4*r^2 := by nlinarith [h.1,h.2]
  have he : exp u ≤ 1/(1-u) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-u)]
    refine (mul_le_mul_of_nonneg_left
      (show 1-u ≤ exp (-u) by linarith [add_one_le_exp (-u)]) (exp_pos u).le).trans_eq ?_
    rw [← exp_add,add_neg_cancel,exp_zero]
  refine he.trans ?_
  change 1/(1-u) ≤ exp (8*r^2)+u
  rw [div_le_iff₀ (by linarith : 0 < 1-u)]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (8*r^2)) (by linarith : 0 ≤ 1-u)
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hm (sq_nonneg r)]

theorem shift (hf : changes F) (hr : 0 ≤ r) (hu : r ≤ 1/4)
    (g : X → Y) (hx : x ∈ A) :
    ∑ y, (part (cell A g) x y).card * exp (r*(mean (part (cell A g) x y) F - mean (cell A g) F))
      ≤ (cell A g).card * exp (8*r^2) := by
  let S := cell A g
  have h (y : Y) : (part S x y).card * exp (r*(mean (part S x y) F - mean S F)) ≤
      (part S x y).card * (exp (8*r^2)+r*(mean (part S x y) F - mean S F)) := by
    rcases (part S x y).eq_empty_or_nonempty with h|h
    · simp [h]
    have h₁ := gap (reverse hf) hx h
    rw [minus,minus] at h₁
    exact mul_le_mul_of_nonneg_left (bound hr hu (gap hf hx h) (by linarith)) (Nat.cast_nonneg _)
  refine (sum_le_sum (fun y _ => h y)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,MeanBI50.constant]
  have ht (y : Y) : (part S x y).card*(r*(mean (part S x y) F-mean S F)) =
      r*((part S x y).card*mean (part S x y) F-(part S x y).card*mean S F) := by ring
  simp only [ht,← mul_sum,sum_sub_distrib,MeanBI50.total,MeanBI50.constant,sub_self,mul_zero,add_zero]
  rfl

end ShiftBI50
#print axioms ShiftBI50.shift
