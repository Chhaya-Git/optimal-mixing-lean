module
public import Cells107

@[expose] public section

/-! The unmatched rows and the diagonal deficits can be estimated in a
single inequality. The proof counts the mass on the rectangle of unmatched
rows and matched columns. It needs neither a lower bound on the number of
matched columns nor an assumption on where their large entries lie. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1400000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}
variable (H : Balanced x)
include H

private theorem cell_nn (i j : Fin q) : 0 ≤ R x i j :=
  mul_nonneg (Nat.cast_nonneg _) (H.nn i j)

private theorem row_total (i : Fin q) : ∑ j, R x i j = 1 := by
  rw [show R x i = (fun j => (q:ℝ)*x i j) from rfl, ← mul_sum,H.row,
    mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]

private theorem cell_le (i j : Fin q) : R x i j ≤ 1 :=
  (single_le_sum (f:=R x i) (fun k _ => cell_nn H i k) (mem_univ j)).trans_eq
    (row_total H i)

/-- Each row contributes at most one unit to the total squared deviation. -/
theorem local_row (i : Fin q) : rowS x i ≤ 1 := by
  have hq : 0 < (q:ℝ) := by linarith only [size H]
  have hsq : ∑ j, R x i j ^ 2 ≤ 1 := by
    refine le_trans ?_ (row_total H i).le
    exact sum_le_sum fun j _ => pow_two (R x i j) ▸
      mul_le_of_le_one_right (cell_nn H i j) (cell_le H i j)
  have he (j : Fin q) : (R x i j - 1/q)^2 =
      R x i j ^ 2 - (2/(q:ℝ))*R x i j + (1/(q:ℝ))^2 := by ring
  simp only [rowS,he,sum_add_distrib,sum_sub_distrib,←mul_sum,row_total H,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ : (q:ℝ)*(1/(q:ℝ))^2 = 1/q := by field_simp
  rw [h₁,show (2:ℝ)/(q:ℝ) = 2*(1/(q:ℝ)) by ring]
  linarith only [hsq,show 0 ≤ 1/(q:ℝ) by positivity]

private theorem column_cost (j : Fin q) (hj : j ∈ J x) :
    ∑ i ∈ (J x)ᶜ, R x i j ≤ 1 - R x j j := by
  have he : ∑ i, R x i j = 1 := by
    unfold R
    rw [← mul_sum,H.col,mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]
  have hs : (J x)ᶜ ⊆ univ.erase j := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_compl.mp hi) (e.symm ▸ hj),mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => cell_nn H i j)).trans_eq ?_
  exact eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ j)).trans he)

/-- Each cell of the rectangle either counts as tiny or uses more than
1/(2q) of the available off-diagonal mass of its column. -/
theorem rectangle :
    ((J x)ᶜ.card:ℝ) * (J x).card ≤ (tinyCount x:ℝ) +
      2*q * ∑ j ∈ J x, (1-R x j j) := by
  have hq : 0 < (q:ℝ) := by linarith only [size H]
  have point (i j : Fin q) :
      (1:ℝ) ≤ (if tiny x i j then 1 else 0) + 2*q*R x i j := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (cell_nn H i j))
    · next h =>
        rw [zero_add,mul_comm]
        exact ((div_lt_iff₀ (by positivity)).mp (lt_of_not_ge h)).le
  have hr (i : Fin q) : ((J x).card:ℝ) ≤ ((J x).filter (tiny x i)).card +
      2*q*∑ j ∈ J x, R x i j := by
    have h := sum_le_sum (s:=J x) fun j _ => point i j
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole,←mul_sum] at h
    exact h
  have h := sum_le_sum (s:=(J x)ᶜ) fun i _ => hr i
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,
    sum_comm (s:=(J x)ᶜ) (t:=J x)] at h
  unfold tinyCount
  rw [Nat.cast_sum]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum (column_cost H)) (by positivity)))

/-- A product bound avoids any separate lower bound on the number of matched rows. -/
theorem local_product :
    (((J x)ᶜ.card:ℝ) + ∑ i ∈ J x,(1-R x i i))*dev x ≤
      (q:ℝ)*((∑ i ∈ (J x)ᶜ,rowS x i)+3*∑ i ∈ J x,(1-R x i i)) + (tinyCount x:ℝ) := by
  have h0 : 0 ≤ ∑ i ∈ (J x)ᶜ, rowS x i := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hδ : 0 ≤ ∑ i ∈ J x, (1-R x i i) := sum_nonneg fun i _ => sub_nonneg.mpr (cell_le H i i)
  have hb : ((J x)ᶜ.card:ℝ) ≤ q := by exact_mod_cast ((card_le_univ _).trans_eq (Fintype.card_fin q))
  have hrow (A : Finset (Fin q)) : ∑ i ∈ A,rowS x i ≤ (A.card:ℝ) :=
    (sum_le_sum (s:=A) fun i _ => local_row H i).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one])
  have htotal : dev x ≤ (q:ℝ) := (hrow univ).trans_eq (by rw [card_univ,Fintype.card_fin])
  have hsplit : dev x ≤ ((J x).card:ℝ) + ∑ i ∈ (J x)ᶜ, rowS x i := by
    change ∑ i, rowS x i ≤ _
    rw [← sum_add_sum_compl (J x)]
    exact add_le_add (hrow _) le_rfl
  linarith only [rectangle H, mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg (α:=ℝ) ((J x)ᶜ.card)),
    mul_le_mul_of_nonneg_right hb h0, mul_le_mul_of_nonneg_left htotal hδ]

variable {ℓ ε : ℝ}

theorem localise_linear (hl : 3 ≤ ℓ) (hs : 0 < dev x)
    (hcost : ℓ*((∑ i ∈ (J x)ᶜ, rowS x i)+(∑ i ∈ J x, (1-R x i i))) + (tinyCount x:ℝ)/q ≤ ε * dev x) :
    ((J x)ᶜ.card:ℝ)+(∑ i ∈ J x,(1-R x i i)) ≤ ε*q := by
  have h0 : 0 ≤ ∑ i ∈ (J x)ᶜ, rowS x i := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hδ : 0 ≤ ∑ i ∈ J x, (1-R x i i) := sum_nonneg fun i _ => sub_nonneg.mpr (cell_le H i i)
  have hq : 0 < (q:ℝ) := by linarith only [size H]
  have he : (∑ i ∈ (J x)ᶜ,rowS x i)+3*∑ i ∈ J x,(1-R x i i) ≤
      ℓ*((∑ i ∈ (J x)ᶜ, rowS x i)+(∑ i ∈ J x, (1-R x i i))) := by
    linarith only [h0, mul_le_mul_of_nonneg_right hl (add_nonneg h0 hδ)]
  have hc := mul_le_mul_of_nonneg_left hcost hq.le
  rw [mul_add,mul_div_cancel₀ _ hq.ne'] at hc
  apply le_of_mul_le_mul_right _ hs
  linarith only [local_product H,mul_le_mul_of_nonneg_left he hq.le,hc]

theorem localise (hl : 3 ≤ ℓ) (hs : 0 < dev x)
    (hcost : ℓ*((∑ i ∈ (J x)ᶜ, rowS x i)+(∑ i ∈ J x, (1-R x i i))) + (tinyCount x:ℝ)/q ≤ ε * dev x)
    (hsmall : ε*q ≤ (q:ℝ)^(9/10:ℝ)) :
    ((J x)ᶜ.card:ℝ)+(∑ i ∈ J x,(1-R x i i)) ≤ (q:ℝ)^(9/10:ℝ) :=
  (localise_linear H hl hs hcost).trans hsmall

end PaperB.Overlap107
#print axioms PaperB.Overlap107.local_row
#print axioms PaperB.Overlap107.rectangle
#print axioms PaperB.Overlap107.local_product
#print axioms PaperB.Overlap107.localise_linear
#print axioms PaperB.Overlap107.localise
