module
public import EigenStep116
public import Transition116

@[expose] public section

/-! A weighted row and column estimate gives geometric decay of entries
directly, even for a transition operator with a repeated eigenvalue. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1300000
variable {q : ℕ} {b C θ : ℝ} {f : Fin q → Fin q → ℂ}

structure BoundsIter116 (b C : ℝ) (f : Fin q → Fin q → ℂ) : Prop where
  nn : 0 ≤ C
  centre : (∑ i, row116 f i) = 0
  entry : ∀ i j, i ≠ j → ‖f i j‖ ≤ C
  rows : ∀ i, ‖row116 f i‖ ≤ C
  cols : ∀ i, b*‖col116 f i‖ ≤ C

private theorem iter_add116 {a x y : ℂ}
    (hb : 0 < b) (ha : ‖a‖ ≤ b/2) (ht : |θ| ≤ b^2/2)
    (hx : ‖x‖ ≤ C) (hy : b*‖y‖ ≤ C) :
    ‖a*x+(θ:ℂ)*y‖ ≤ C*b := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ := mul_le_mul ha hx (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (norm_nonneg y)
  have h₃ := mul_le_mul_of_nonneg_left hy hb.le
  linarith only [h₁,h₂,h₃]

theorem BoundsIter116.step (H : BoundsIter116 b C f)
    (hq : 2 ≤ q) (hb : 0 < b) (hb' : b ≤ 1)
    (ha : |base116 q θ| ≤ b/2) (ht : |θ| ≤ b^2/2) :
    BoundsIter116 b (C*b) (step116 θ f) := by
  have ha' : ‖(base116 q θ:ℂ)‖ ≤ b/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ha
  refine ⟨mul_nonneg H.nn hb.le,(step_total116 hq θ f).trans H.centre,?_,?_,?_⟩
  · intro i j hij
    rw [step116,ite_eq_right hij]
    exact iter_add116 hb ha' ht (H.rows j)
      ((mul_le_of_le_one_left (norm_nonneg _) hb').trans (H.entry j i hij.symm))
  · intro i
    rw [step_row116 θ f H.centre]
    exact iter_add116 hb (show ‖-(base116 q θ:ℂ)‖ ≤ b/2 by rw [norm_neg]; exact ha')
      ht (H.rows i) (H.cols i)
  · intro i
    rw [step_col116 hq,mul_comm C]
    exact mul_le_mul_of_nonneg_left (H.rows i) hb.le

theorem BoundsIter116.iter (H : BoundsIter116 b C f)
    (hq : 2 ≤ q) (hb : 0 < b) (hb' : b ≤ 1)
    (ha : |base116 q θ| ≤ b/2) (ht : |θ| ≤ b^2/2) (n : ℕ) :
    BoundsIter116 b (C*b^n) (((step116 θ)^[n]) f) := by
  induction n with
  | zero => simpa using H
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,←mul_assoc]
    exact ih.step hq hb hb' ha ht

theorem iter_entry116 (hq : 2 ≤ q) {b C θ : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (ha : |base116 q θ| ≤ b/2) (ht : |θ| ≤ b^2/2) (hc : 0 ≤ C)
    {f : Fin q → Fin q → ℂ} (hz : (∑ i, row116 f i) = 0)
    (hf : ∀ i j, i ≠ j → ‖f i j‖ ≤ C) (hg : ∀ i, ‖row116 f i‖ ≤ C)
    (hk : ∀ i, b*‖col116 f i‖ ≤ C) (n : ℕ) (i j : Fin q) (hij : i ≠ j) :
    ‖((step116 θ)^[n]) f i j‖ ≤ C*b^n := by
  have H : BoundsIter116 b C f := ⟨hc,hz,hf,hg,hk⟩
  exact (H.iter hq hb hb' ha ht n).entry i j hij

end PaperB.Overlap107
#print axioms PaperB.Overlap107.BoundsIter116.step
#print axioms PaperB.Overlap107.BoundsIter116.iter
#print axioms PaperB.Overlap107.iter_entry116
