module
public import Row87

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The row needs two deterministic comparisons. On a retained label the
singleton charge pays at least θ times its flexible mass. On an omitted
label the signed tangent pays that amount, including the cost of reducing
the number of required labels. -/
private theorem charge_sum (v u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hs : ∑ i, v i = 1) (R K : Finset α) (hK : K ⊆ R) (d : ℕ)
    (C S θ : ℝ)
    (small : ∀ i ∈ K, θ ≤ (1-exp (-1)) * d * (1-v i)^(d-1))
    (large : ∀ i ∈ R \ K, C + θ * u i ≤ S * v i) :
    C * (↑((R \ K).card) : ℝ) + θ * (∑ i ∈ R, u i) ≤
      S * (∑ i ∈ R \ K, v i) + charge v u d R := by
  have hp (i : α) := (hu i).trans (hv i)
  let F := fun i => (1-exp (-1)) * ((d:ℝ)*u i*(1-v i)^(d-1))
  have hF (i : α) : 0 ≤ F i :=
    mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (hu i))
        (pow_nonneg (one_sub_nonneg_of_prob v i hp hs) _))
  have hk : θ * ∑ i ∈ K, u i ≤ ∑ i ∈ K, F i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_right (small i hi) (hu i)).trans_eq (by unfold F; ring)
  have hg := sum_le_sum large
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, mul_comm _ C] at hg
  have hsum := add_le_add hg hk
  have hcost : ∑ i ∈ K, F i ≤ charge v u d R := by
    unfold charge
    rw [mul_sum]
    exact sum_le_sum_of_subset_of_nonneg hK (fun i _ _ => hF i)
  rw [← sum_sdiff hK, mul_add]
  linarith only [hsum,hcost]

/-- A finite form of the one-row estimate in §7. The cost vanishes
exactly for the original set of Q names and no exterior or flexible mass.
The coefficient θ is in probability units, before asymptotic substitution. -/
theorem finite_row (v u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hs : ∑ i, v i = 1) (R K : Finset α) (hK : K ⊆ R) (hne : K.Nonempty)
    {d Q : ℕ} (hr : R.card ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : scaleD d Q / Q ≤ 1/20) (hpos : 0 < tiltedHit v u d R) (θ : ℝ)
    (small : ∀ i ∈ K, θ ≤ (1-exp (-1)) * d * (1-v i)^(d-1))
    (large : ∀ i ∈ R \ K, stepCost d Q + slope d Q K.card / Q + θ*u i ≤
      slope d Q K.card * v i) :
    log (tiltedHit v u d R) ≤ log (p d Q) +
      ((Q:ℝ)-R.card) * (stepCost d Q + slope d Q K.card / Q) -
      slope d Q K.card * (1-∑ i ∈ R, v i) - θ * ∑ i ∈ R, u i := by
  have h := (raw_row_log v u hu hv hs R K hK hne ((card_le_card hK).trans hr)
    hQ hd ht hpos).2.2
  apply h.trans
  have c := charge_sum v u hu hv hs R K hK d
    (stepCost d Q + slope d Q K.card / Q) (slope d Q K.card) θ small large
  have hc : (↑((R \ K).card) : ℝ) = (R.card:ℝ) - K.card := by
    rw [card_sdiff_of_subset hK, Nat.cast_sub (card_le_card hK)]
  rw [hc, sum_sdiff_eq_sub hK] at c
  have hq0 : (Q:ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have e : (Q:ℝ) * (slope d Q K.card / Q) = slope d Q K.card := by field_simp
  linear_combination c - e
end PaperB.Penalty87
#print axioms PaperB.Penalty87.finite_row
