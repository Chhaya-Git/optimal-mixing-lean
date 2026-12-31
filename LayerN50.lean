module
public import EnergyN50

@[expose] public section

/-! At least an inverse power of the square root of the degree per vertex lies in the regular slice. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace LayerN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

lemma loss (n d : ℕ) :
    (4*exp 1*√d)^n * exp n ≤ exp (4*n)*√d^n := by
  have he : (4:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [add_one_le_exp 1]
  rw [mul_pow (4*exp 1),mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he (exp_pos 1).le) n)
    (exp_pos _).le) ?_
  rw [← exp_add,← exp_nat_mul,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem layer (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V) (h : Fintype.card V*d = 2*m) :
    (((GraphY50.all V).card.choose m):ℝ) ≤
      (regular V d).card * (exp (4*Fintype.card V)*√d^Fintype.card V) := by
  have he := (EnergyN50.lower hd hn h).trans (mul_le_mul_of_nonneg_right
    (PartitionN50.upper hd h) (exp_pos _).le)
  rw [SliceY50.layer,card_powersetCard,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (loss _ _) (Nat.cast_nonneg _))

end LayerN50
#print axioms LayerN50.layer
