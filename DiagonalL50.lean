module
public import BothL50

@[expose] public section

/-! The forbidden diagonal saves at least m/q in the exponent, including imbalanced colour classes. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace DiagonalL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open LawL50

variable (H : Profile D m)
include H

lemma total :
    ∑ i, (freq D i:ℝ) = 2*(m:ℝ) := by exact_mod_cast H.total

lemma pairs :
    ∑ e ∈ GraphY50.all C, D e.1 e.2 = m := by
  have he := BothL50.paired (fun i j => (D i j:ℝ))
    (fun i j => by rw [H.sym i j])
  have ht : (∑ i, ∑ j, (D i j:ℝ)) = 2*(m:ℝ) := by
    simpa only [freq,Nat.cast_sum] using total H
  simp only [ht,H.zero,Nat.cast_zero,sum_const_zero,add_zero] at he
  have hu : ∑ e ∈ GraphY50.all C, (D e.1 e.2:ℝ) = m := by linarith
  exact_mod_cast hu

lemma diagonal (hq : 0 < Fintype.card C) (hm : 0 < m) :
    (∑ e ∈ GraphY50.all C, cross D m e.1 e.2) ≤ (m:ℝ)-m/(Fintype.card C:ℝ) := by
  let f := fun i => (freq D i:ℝ)
  have ht : ∑ i, f i = 2*(m:ℝ) := total H
  have hs := BothL50.paired (fun i j => f i * f j) (fun _ _ => mul_comm _ _)
  simp only [← mul_sum,← sum_mul,ht] at hs
  have hu := sum_mul_sq_le_sq_mul_sq (univ : Finset C) (fun _ => (1:ℝ)) f
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,ht,pow_two] at hu
  unfold cross
  rw [← sum_div]
  change (∑ e ∈ GraphY50.all C, f e.1*f e.2)/(2*m) ≤ _
  field_simp
  linarith only [hu,congrArg (fun x => x*(Fintype.card C:ℝ)) hs]

end DiagonalL50
#print axioms DiagonalL50.pairs
#print axioms DiagonalL50.diagonal
