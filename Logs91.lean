module
public import Family90

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

theorem fraction_le_one [Nonempty V] (S : Finset V) : fractionOf S ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact (div_le_one hn).mpr (by exact_mod_cast S.card_le_univ)

/-- The fraction of active sites lies in [0,1], so a palette of size
greater than one gives a positive argument to the properness logarithm. -/
theorem proper_cost_eq [Nonempty V] (c : V → α) (blank : α) (M : ℕ)
    (hp : 1 < (Fintype.card α : ℝ) - 1) :
    properCost c blank M =
      exp (SlotsBF50.budget (α × Bool × Bool) M +
        (M : ℝ) * log (1 - (1 - fractionOf (exterior c blank))^2 /
          ((Fintype.card α : ℝ) - 1))) := by
  have hb : 0 ≤ fractionOf (exterior c blank) := by unfold fractionOf; positivity
  have ht : (1 - fractionOf (exterior c blank))^2 ≤ 1 := by
    exact pow_le_one₀ (sub_nonneg.mpr (fraction_le_one _)) (sub_le_self _ hb)
  have ha : 0 < 1 - (1 - fractionOf (exterior c blank))^2 /
      ((Fintype.card α : ℝ) - 1) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr (ht.trans_lt hp))
  rw [properCost, exp_add, exp_nat_mul, exp_log ha]

/-- Charge the exterior at rate r and each other vertex at the
logarithm of the number of available nonblank labels. -/
theorem data_weight_eq (c : V → α) (blank : α) (r : ℝ)
    (hp : 1 < (Fintype.card α : ℝ) - 1) :
    dataWeight blank r c =
      exp (-r * (exterior c blank).card -
        ((Fintype.card V : ℝ) - (exterior c blank).card) *
        log ((Fintype.card α : ℝ) - 1)) := by
  have hcard : (Fintype.card V : ℝ) - (exterior c blank).card =
      ((exterior c blank)ᶜ.card : ℝ) := by
    apply sub_eq_of_eq_add
    exact_mod_cast (card_compl_add_card (exterior c blank)).symm
  rw [dataWeight, hcard, exp_sub, exp_nat_mul, exp_log (zero_lt_one.trans hp),
    one_div, inv_pow, div_eq_mul_inv]

end PaperB.Penalty87

#print axioms PaperB.Penalty87.fraction_le_one
#print axioms PaperB.Penalty87.proper_cost_eq
#print axioms PaperB.Penalty87.data_weight_eq
