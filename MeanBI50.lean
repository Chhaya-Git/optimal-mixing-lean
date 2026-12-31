module
public import CellBI50

@[expose] public section

/-! Revealing one image raises the conditional mean by at most two. -/
noncomputable section
open scoped Classical
open Finset Real
namespace MeanBI50
set_option maxHeartbeats 1800000
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {S : Finset (X ≃ Y)} {A : Finset X} {e : X ≃ Y} {x : X} {y z : Y}
    {F : (X ≃ Y) → ℝ} {a b c r u v : ℝ}

open CellBI50

def mean (S : Finset (X ≃ Y)) (F : (X ≃ Y) → ℝ) :=
  (∑ e ∈ S, F e)/S.card

omit [Fintype X] [Fintype Y] in
lemma sum (S : Finset (X ≃ Y)) (F : (X ≃ Y) → ℝ) :
    S.card*mean S F = ∑ e ∈ S, F e := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  have hp := card_pos.mpr h
  rw [mean,mul_div_cancel₀ _ (by positivity)]

omit [Fintype X] in
lemma partition (S : Finset (X ≃ Y)) (x : X) (F : (X ≃ Y) → ℝ) :
    (∑ y, ∑ e ∈ part S x y, F e) = ∑ e ∈ S, F e :=
  sum_fiberwise _ (fun e : X ≃ Y => e x) F

omit [Fintype X] in
lemma constant (S : Finset (X ≃ Y)) (x : X) (r : ℝ) :
    (∑ y, (part S x y).card*r) = S.card*r := by
  simpa only [sum_const,nsmul_eq_mul] using partition S x (fun _ => r)

omit [Fintype X] in
lemma total (S : Finset (X ≃ Y)) (x : X) (F : (X ≃ Y) → ℝ) :
    (∑ y, (part S x y).card*mean (part S x y) F) = S.card*mean S F := by
  simp only [MeanBI50.sum,partition]

variable {g : X → Y} (hf : changes F) (hx : x ∈ A)
    (hy : (part (cell A g) x y).Nonempty)
include hf hx hy

lemma compare (z : Y) :
    (part (cell A g) x z).card*mean (part (cell A g) x y) F ≤
      ∑ e ∈ part (cell A g) x z, (F e+2) := by
  rcases (part (cell A g) x z).eq_empty_or_nonempty with h|h
  · simp [h]
  have b := bijection hx hy h
  rw [← card_nbij _ b.1 b.2.1 b.2.2,MeanBI50.sum]
  refine (sum_le_sum (fun e _ => hf e y z)).trans_eq ?_
  exact sum_nbij _ b.1 b.2.1 b.2.2 (fun _ _ => rfl)

lemma gap : mean (part (cell A g) x y) F ≤ mean (cell A g) F+2 := by
  have ht := sum_le_sum (s:=univ) (fun z _ => compare hf hx hy z)
  rw [constant,partition,sum_add_distrib,← MeanBI50.sum,sum_const,nsmul_eq_mul,← mul_add] at ht
  have hp : 0 < (cell A g).card := card_pos.mpr (hy.mono (filter_subset _ _))
  exact le_of_mul_le_mul_left ht (by positivity)

end MeanBI50
#print axioms MeanBI50.gap
