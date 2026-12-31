module
public import Classes89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real HistBE50 ModeBE50
variable {V α : Type*} [Fintype V] [DecidableEq α] [Fintype α]

/-- The cost of all tested histograms is bounded by the square of
the number of possible types times the price of one cell. -/
theorem class_cost_bound [Nonempty V] (d : ℕ) (c : V → α) (F Y : Finset V) :
    let t := profile c F Y
    let rep := Function.invFun t
    (∑ i ∈ Y.image t, classCost d c F Y (rep i)) ≤
      (Fintype.card (α × Bool × Bool) : ℝ)^2 *
      (1 + log (2*(Fintype.card V : ℝ)*d + 1)) := by
  intro t rep
  let L := 1 + log (2*(Fintype.card V : ℝ)*d + 1)
  let K : ℝ := Fintype.card (α × Bool × Bool)
  have hL : 0 ≤ L := add_nonneg zero_le_one (log_nonneg (by
    exact le_add_of_nonneg_left (by positivity)))
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hsingle (z : V) : classCost d c F Y z ≤ K*L := by
    unfold classCost price
    apply mul_le_mul_of_nonneg_left _ hK
    apply add_le_add le_rfl
    apply log_le_log (by positivity)
    simp only [Positions, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      Nat.cast_mul, mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _))
      (by norm_num)) _
  calc
    _ ≤ ∑ _i ∈ Y.image t, K*L := sum_le_sum fun i _ => hsingle (rep i)
    _ = (Y.image t).card * (K*L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K * (K*L) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ _)) (mul_nonneg hK hL)
    _ = _ := by rw [← mul_assoc, ← sq]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.class_cost_bound
