module
public import Test71

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Scale71
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Moment70
variable {G : Network V} {A B S T : Finset V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}

namespace Shape
variable (h : Shape n d ℓ L v)
include h

omit h in
lemma weight (n k : ℕ) (ℓ : ℝ) : (n.choose k:ℝ) * exp (-ℓ*k) ≤ exp (n*exp (-ℓ)) := by
  have e := UnionH50.subsets (Fin n) ℓ
  rw [Fintype.card_fin] at e
  have t : (n.choose k:ℝ) = ((powersetCard k (univ (α:=Fin n))).card:ℝ) := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  rw [t,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ e
  refine le_trans (sum_congr rfl (g:=fun A : Finset (Fin n) => exp (-ℓ*A.card))
    (fun A hA => by rw [(mem_powersetCard.mp hA).2])).le ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)

lemma count : (n.choose (sites n d v L):ℝ) ≤ exp (2*(order ℓ (sites n d v L):ℝ)) := by
  have t : (n:ℝ)*exp (-ℓ) ≤ (sites n d v L:ℝ) := by
    rw [exp_neg,h.log,←div_eq_mul_inv,div_le_iff₀ h.hd,mul_comm]
    exact h.ample
  apply le_of_mul_le_mul_right _ (exp_pos (-ℓ*(sites n d v L:ℝ)))
  rw [←exp_add]
  refine (weight _ _ _).trans (exp_le_exp.mpr ?_)
  have hu := Nat.le_ceil ((sites n d v L:ℝ)*ℓ)
  unfold order
  linarith only [t,hu,mul_le_mul_of_nonneg_left (show 1 ≤ ℓ by linarith [h.hl])
    (Nat.cast_nonneg (α:=ℝ) (sites n d v L))]

lemma rare : err n d (sites n d v L) (order ℓ (sites n d v L)) L (1/ℓ) (unitCost v L) ≤
    exp (-(order ℓ (sites n d v L):ℝ)) := by
  unfold err unitCost
  rw [←exp_nat_mul,←exp_sub]
  refine (mul_le_mul_of_nonneg_right h.count (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  linarith only [h.gain,Nat.cast_nonneg (α:=ℝ) (order ℓ (sites n d v L))]

#print axioms rare
end Shape

end Scale71
