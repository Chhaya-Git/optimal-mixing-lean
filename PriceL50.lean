module
public import ExponentL50

@[expose] public section

/-! Every table admits a row law with a uniform bound on the number of compatible pairings. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace PriceL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open ExponentL50 LawL50 DenominatorN50 WeightedA50

lemma product (H : Profile D m) (hq : 0 < Fintype.card C) (hm : 0 < m) :
    (ways D:ℝ) ≤
      exp (extra (Fintype.card C) m - m)*(2*(m:ℝ))^m * weight D (z D) := by
  let f := fun i j => z D i j ^ D i j
  have hf : ∀ i, f i i = 1 := fun i => by simp [f,H.zero]
  have he : ∀ e : C × C, ((D e.1 e.2).factorial:ℝ) ≤
      exp (exponent D m e)*(2*(m:ℝ))^(D e.1 e.2)*(f e.1 e.2*f e.2 e.1) :=
    fun _ => LawL50.volume H hm _ _
  have ht := prod_le_prod₀ (s:=GraphY50.all C)
    (fun _ _ => Nat.cast_nonneg _) (fun e _ => he e)
  rw [prod_mul_distrib,prod_mul_distrib,← exp_sum,prod_pow_eq_pow_sum,
    DiagonalL50.pairs H,BothL50.product f hf] at ht
  rw [ways,Nat.cast_prod]
  refine ht.trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ExponentL50.sum H hq hm)) (by positivity)
  exact prod_nonneg fun i _ => prod_nonneg fun j _ =>
    pow_nonneg ((law D hq i).nonneg j) _

theorem bound (hq : 0 < Fintype.card C) (hm : 0 < m) (h : n*d = 2*m) :
    Price C m (DenominatorN50.volume n d m * exp (extra (Fintype.card C) m)) := by
  intro D H
  refine ⟨z D,law D hq,le_trans (product H hq hm) ?_⟩
  have he : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast h
  rw [DenominatorN50.volume,he,sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)

end PriceL50
#print axioms PriceL50.product
#print axioms PriceL50.bound
