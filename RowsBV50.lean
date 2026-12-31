module
public import RowBV50

@[expose] public section

/-! Tensor the clipped exponential over all outside vertices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace RowsBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open ClipBV50 RowBV50

def total (L m : ℝ) (a : I → ℝ) (w : V × Fin d → I) :=
  ∑ v : V, clip L (value d m a (fun j => w (v,j)))

lemma product (p a : I → ℝ) (V : Type*) [Fintype V] (d : ℕ) (L m t : ℝ) :
    (∑ w : V × Fin d → I, weight p w*exp (t^2*total L m a w)) =
      (DrawO50.E p (fun w : Fin d → I => exp (t^2*clip L (value d m a w))))^(Fintype.card V) := by
  rw [← Equiv.sum_comp (Equiv.curry V (Fin d) I).symm]
  let F := fun w : Fin d → I => weight p w * exp (t^2*clip L (value d m a w))
  have he (w : V → Fin d → I) :
      weight p ((Equiv.curry V (Fin d) I).symm w) *
        exp (t^2*total L m a ((Equiv.curry V (Fin d) I).symm w)) = ∏ x,F (w x) := by
    unfold F
    rw [prod_mul_distrib,weight,Fintype.prod_prod_type,total,mul_sum,Real.exp_sum]
    rfl
  simp only [he]
  rw [factor (fun _ : V => F),prod_const,card_univ]
  unfold DrawO50.E
  congr 1
  exact sum_congr (by ext; simp) fun _ _ => rfl

lemma tail (h : Law p) (hd : 0 < d) (ht : ∀ i, |t/√(d:ℝ)*a i| ≤ 1/100)
    (hp : 0 ≤ t) (hL : 4*t*L ≤ 1/1000) (hv : t^2*second p a ≤ 1/100) (B : ℝ) :
    (∑ w : V × Fin d → I with B < total L (TiltBO50.E p a) a w, weight p w) ≤
      exp (t^2*(11/10*Fintype.card V*second p a-B)) := by
  let X := fun w : V × Fin d → I => total L (TiltBO50.E p a) a w
  apply le_of_mul_le_mul_right _ (exp_pos (t^2*B))
  rw [sum_mul,← exp_add]
  refine le_trans (b:=(∑ w, weight p w * exp (t^2*X w))) ?_ ?_
  · refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun w _ _ => mul_nonneg (DrawO50.positive h w) (exp_pos _).le))
    exact fun w hw => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2.le (sq_nonneg _)))
      (DrawO50.positive h w)
  unfold X
  rw [product]
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    mul_nonneg (DrawO50.positive h _) (exp_pos _).le) (row h hd ht hp hL hv) _).trans_eq ?_
  rw [← exp_nat_mul];congr 1;ring

end RowsBV50
#print axioms RowsBV50.tail
