module
public import DiagonalQ50

@[expose] public section

/-! Price each empirical histogram by its own row laws. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace PriceQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open ExponentL50 LawL50 DenominatorN50 DiagonalQ50 CountA50

variable (H : Profile D m) (he : heavy D m B u) (hu : 0 ≤ u) (hq : 1 < B.card) (hm : 0 < m)
include H he hu hq hm

lemma product :
    (ways D:ℝ) ≤
      exp (surcharge (Fintype.card C) m B.card u - m)*(2*(m:ℝ))^m * weight D (z D) := by
  have hq' : 0 < Fintype.card C := lt_trans (by decide : 0 < 1) (hq.trans_le (card_le_univ _))
  let f := fun i j => z D i j ^ D i j
  have hf : ∀ i, f i i = 1 := fun i => by simp [f,H.zero]
  have ht₁ : ∀ e : C × C, ((D e.1 e.2).factorial:ℝ) ≤
      exp (exponent D m e)*(2*(m:ℝ))^(D e.1 e.2)*(f e.1 e.2*f e.2 e.1) :=
    fun _ => LawL50.volume H hm _ _
  have ht := prod_le_prod₀ (s:=GraphY50.all C)
    (fun _ _ => Nat.cast_nonneg _) (fun e _ => ht₁ e)
  rw [prod_mul_distrib,prod_mul_distrib,← exp_sum,prod_pow_eq_pow_sum,
    DiagonalL50.pairs H,BothL50.product f hf] at ht
  rw [ways,Nat.cast_prod]
  refine ht.trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (DiagonalQ50.sum H he hu hq hm)) (by positivity)
  exact prod_nonneg fun i _ => prod_nonneg fun j _ =>
    pow_nonneg ((law D hq' i).nonneg j) _

theorem price (h : n*d = 2*m) :
    (ways D:ℝ) ≤ (DenominatorN50.volume n d m *
      exp (surcharge (Fintype.card C) m B.card u)) * weight D (z D) := by
  refine le_trans (product H he hu hq hm) ?_
  have hn : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast h
  rw [DenominatorN50.volume,hn,sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)

end PriceQ50
#print axioms PriceQ50.price
