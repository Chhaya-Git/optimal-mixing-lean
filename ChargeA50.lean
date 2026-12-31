module
public import WeightedA50

@[expose] public section

/-! Pass from ordered networks to probabilities in the uniform regular graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace ChargeA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open ScopeH50 EnsembleY50 DenominatorN50

theorem convert (H : Data (Fintype.card V) d ℓ) (hm : Fintype.card V*d = 2*m)
    (Q : Network V → Prop) {Y : ℝ}
    (h : (↑((ensemble V d).filter Q).card:ℝ)*(d.factorial:ℝ)^Fintype.card V ≤ Y) :
    uniform d Q * volume (Fintype.card V) d m ≤ Y*exp (8*Fintype.card V) := by
  have hp : 0 ≤ uniform d Q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (DenominatorN50.data H hm) hp) ?_
  have hu : uniform d Q * (ensemble V d).card ≤ ((ensemble V d).filter Q).card := by
    rw [uniform]
    by_cases ht : (ensemble V d).card = 0
    · rw [ht,Nat.cast_zero,mul_zero]
      exact Nat.cast_nonneg _
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hu (by positivity)).trans h) (exp_pos _).le

end ChargeA50
#print axioms ChargeA50.convert
