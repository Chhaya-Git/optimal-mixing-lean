module
public import Margin88

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Real Finset PaperB.Draw84
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem tilted_nonneg (v u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (d : ℕ) (R : Finset α) : 0 ≤ tiltedHit v u d R := by
  let F := fun N M : α → ℕ => if ∀ i ∈ R, 0 < N i then
    exp (-(↑((R.filter (fun i => N i = 1 ∧ M i = 1)).card) : ℝ)) else 0
  suffices hm : ∀ N M, 0 ≤ marked v u d F N M from hm 0 0
  induction d with
  | zero =>
    intro N M
    rw [marked]
    unfold F
    split
    · exact (exp_pos _).le
    · exact le_rfl
  | succ d ih =>
    intro N M
    rw [marked]
    exact sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hv i)) (ih _ _))
      (mul_nonneg (hu i) (ih _ _))

/-- Product of the row estimates prior to imposing the pairing-table
histograms. The two incidence inequalities use unnormalised sums on Y.
The label set may vary by row, including the identity of its excluded
own colour. Only the number of required colours is common. -/
theorem rows_product {β : Type*} (Y : Finset β) (R : β → Finset α)
    (v u : β → α → ℝ)
    (hu : ∀ z ∈ Y, ∀ i, 0 ≤ u z i)
    (hv : ∀ z ∈ Y, ∀ i, u z i ≤ v z i)
    (hs : ∀ z ∈ Y, ∑ i, v z i = 1)
    {d Q m : ℕ} (hm : ∀ z ∈ Y, (R z).card = m)
    (hr : m ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (hA : 200 ≤ (d:ℝ)/Q) (ht : scaleD d Q / Q ≤ 1/1000)
    {h : ℝ} (hh : 4 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hwin : h*exp (4*h/3) ≤ (d:ℝ)/Q+h) (hsize : (d:ℝ) ≤ m*((d:ℝ)/Q+h))
    {b f e₁ e₂ : ℝ} (hb : 0 ≤ b) (hroom : ((Q:ℝ)-m)/Q ≤ 81/100*b)
    (hext : Y.card*b - e₁ ≤ ∑ z ∈ Y, (1 - ∑ i ∈ R z, v z i))
    (hflex : Y.card*f - e₂ ≤ ∑ z ∈ Y, ∑ i ∈ R z, u z i) :
    (∏ z ∈ Y, tiltedHit (v z) (u z) d (R z)) ≤ (p d Q)^Y.card *
      exp (-(17/100)*scaleD d Q*Y.card*b - strength d Q h*Y.card*f +
        scaleD d Q*e₁ + strength d Q h*e₂) := by
  let L := fun z => rowExponent d Q h ((Q:ℝ)-m)
    (1-∑ i ∈ R z, v z i) (∑ i ∈ R z, u z i)
  have hsingle (z) (hz : z ∈ Y) :
      tiltedHit (v z) (u z) d (R z) ≤ p d Q * exp (L z) := by
    have h1 := row_probability (v z) (u z) (hu z hz) (hv z hz) (hs z hz) (R z)
      (by rw [hm z hz]; exact hr : (R z).card ≤ Q) hQ hd (by linarith only [ht])
      hh hcut hwin (by rw [hm z hz]; exact hsize)
    rw [hm z hz] at h1
    exact h1
  have hprod := prod_le_prod₀
    (fun z hz => tilted_nonneg (v z) (u z) (hu z hz) (hv z hz) d (R z)) hsingle
  rw [prod_mul_distrib,prod_const, ← Real.exp_sum] at hprod
  apply hprod.trans
  have h0 : 0 < p d Q := by
    have hf := finite_ratio hQ hd (show Q-1 < Q by omega)
      (show scaleD d Q / Q ≤ 1/20 by linarith only [ht])
    rw [Nat.sub_add_cancel (show 1 ≤ Q by omega)] at hf
    exact hf.1
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0.le _)
  apply exp_le_exp.mpr
  have hsum := summed_margin hQ hA ht (show 0 ≤ h by linarith) (Nat.cast_nonneg Y.card)
    hb (show (0:ℝ) ≤ Q-(m:ℝ) from sub_nonneg.mpr (by exact_mod_cast hr)) hroom hext hflex
  apply le_trans _ hsum
  unfold L rowExponent
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, ← mul_assoc]
end PaperB.Penalty87
#print axioms PaperB.Penalty87.tilted_nonneg
#print axioms PaperB.Penalty87.rows_product
