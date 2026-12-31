module
public import TailO50

@[expose] public section

/-! An arbitrary subset of row arrays enforcing many short lists has small total weight. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace RowsO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

open DrawO50 TailO50

abbrev Rows (V C : Type*) (d : ℕ) := V → Fin d → C
def probability (z : V → C → ℝ) (r : Rows V C d) := ∏ v, weight (z v) (r v)
def count (k : ℕ) (r : Rows V C d) := ∑ v, ind (short k (r v))
def bad (k : ℕ) (p : ℝ) (r : Rows V C d) := p*Fintype.card V < count k r

variable {z : V → C → ℝ}

lemma positive (h : ∀ v, Law (z v)) (r : Rows V C d) :
    0 ≤ probability z r := prod_nonneg fun _ _ => DrawO50.positive (h _) _

theorem transform (h : ∀ v, Law (z v)) (hq : 0 < Fintype.card C) (hs : 0 ≤ s) (k d : ℕ) :
    (∑ r : Rows V C d, probability z r * exp (rate d (Fintype.card C) k s * count k r)) ≤
      (2:ℝ)^Fintype.card V := by
  let f := fun v (u : Fin d → C) =>
    weight (z v) u * exp (rate d (Fintype.card C) k s * ind (short k u))
  have ht (v : V) : ∑ u, f v u ≤ 2 := by
    have he := TailO50.exponential (I:=Fin d) (h v) hq hs k
    rw [Fintype.card_fin] at he
    unfold E at he
    convert he using 2
    congr 1
    exact Subsingleton.elim _ _
  have he : (∏ v, ∑ u, f v u) ≤ ∏ _ : V, (2:ℝ) :=
    prod_le_prod₀ (fun v _ => sum_nonneg fun _ _ =>
      mul_nonneg (DrawO50.positive (h v) _) (exp_pos _).le) (fun v _ => ht v)
  rw [← DrawO50.factor,prod_const,card_univ] at he
  simpa only [f,prod_mul_distrib,← exp_sum,← mul_sum,probability,count] using he

theorem bound (h : ∀ v, Law (z v)) (hq : 0 < Fintype.card C) (hs : 0 ≤ s)
    (hr : 0 ≤ rate d (Fintype.card C) k s)
    (R : Finset (Rows V C d)) (hu : ∀ r ∈ R, bad k p r) :
    (∑ r ∈ R, probability z r) ≤
      2^Fintype.card V * exp (-(rate d (Fintype.card C) k s * (p*Fintype.card V))) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans ?_ (transform h hq hs k d)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun _ _ _ => mul_nonneg (positive h _) (exp_pos _).le))
  exact sum_le_sum fun r hR => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show p*Fintype.card V ≤ count k r from le_of_lt (hu r hR)) hr)) (positive h r)

end RowsO50
#print axioms RowsO50.transform
#print axioms RowsO50.bound
