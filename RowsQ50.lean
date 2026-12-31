module
public import TailQ50

@[expose] public section

/-! The product estimate for arbitrary subsets of row arrays satisfying the restricted short-list test. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace RowsQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open DrawO50 PaletteQ50 TailQ50

def count (B : Finset C) (b : ℝ) (z : V → C → ℝ) (k : ℕ) (r : Rows V C d) :=
  ∑ v, ind (hit B (z v) ≤ b ∧ short B k (r v))

variable {z : V → C → ℝ}

theorem transform (h : ∀ v, Law (z v)) (hq : 1 < B.card) (hs : 0 ≤ s) (k d : ℕ) :
    (∑ r : Rows V C d, RowsO50.probability z r * exp (rate d B.card k s b * count B b z k r)) ≤
      (2:ℝ)^Fintype.card V := by
  let f := fun v (u : Fin d → C) =>
    DrawO50.weight (z v) u * exp (rate d B.card k s b * ind (hit B (z v) ≤ b ∧ short B k u))
  have ht (v : V) : ∑ u, f v u ≤ 2 := by
    have he := TailQ50.masked (b:=b) (I:=Fin d) (h v) hq hs k
    rw [Fintype.card_fin] at he
    unfold E at he
    convert he using 2
    congr 1
    exact Subsingleton.elim _ _
  have he : (∏ v, ∑ u, f v u) ≤ ∏ _ : V, (2:ℝ) :=
    prod_le_prod₀ (fun v _ => sum_nonneg fun _ _ =>
      mul_nonneg (DrawO50.positive (h v) _) (exp_pos _).le) (fun v _ => ht v)
  rw [← DrawO50.factor,prod_const,card_univ] at he
  simpa only [f,prod_mul_distrib,← exp_sum,← mul_sum,RowsO50.probability,count] using he

theorem bound (h : ∀ v, Law (z v)) (hq : 1 < B.card) (hs : 0 ≤ s)
    (hr : 0 ≤ rate d B.card k s b)
    (R : Finset (Rows V C d)) (hu : ∀ r ∈ R, p*Fintype.card V < count B b z k r) :
    (∑ r ∈ R, RowsO50.probability z r) ≤
      2^Fintype.card V * exp (-(rate d B.card k s b * (p*Fintype.card V))) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans ?_ (transform (b:=b) h hq hs k d)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun _ _ _ => mul_nonneg (RowsO50.positive h _) (exp_pos _).le))
  exact sum_le_sum fun r hR => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show p*Fintype.card V ≤ count B b z k r from le_of_lt (hu r hR)) hr)) (RowsO50.positive h r)

end RowsQ50
#print axioms RowsQ50.transform
#print axioms RowsQ50.bound
