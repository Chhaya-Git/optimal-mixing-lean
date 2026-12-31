module
public import RowsQ50

@[expose] public section

/-! The forbidden diagonal saves a factor controlled by the mass of the tested palette, even in a larger ambient palette. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace DiagonalQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open LawL50 ExponentL50 PairL50

def heavy (D : Table C) (m : ℕ) (B : Finset C) (u : ℝ) :=
  u*(2*(m:ℝ)) ≤ ∑ i ∈ B, (freq D i:ℝ)

def surcharge (q m k : ℕ) (u : ℝ) := (q:ℝ)^2 * budget m - m*u^2/(k:ℝ)

variable (H : Profile D m) (he : heavy D m B u) (hu : 0 ≤ u) (hq : 1 < B.card) (hm : 0 < m)
include H he hu hq hm

lemma diagonal :
    (∑ e ∈ GraphY50.all C, cross D m e.1 e.2) ≤ (m:ℝ)-m*u^2/(B.card:ℝ) := by
  let f := fun i => (freq D i:ℝ)
  have ht : ∑ i, f i = 2*(m:ℝ) := DiagonalL50.total H
  have hs := BothL50.paired (fun i j => f i * f j) (fun _ _ => mul_comm _ _)
  simp only [← mul_sum,← sum_mul,ht] at hs
  have hz := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) f
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,one_pow] at hz
  have hr : (u*(2*m))^2 ≤ (B.card:ℝ) * ∑ i, f i ^ 2 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ u*(2*m)) he 2).trans
      (hz.trans (mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)))
  simp only [pow_two] at hr
  unfold cross
  rw [← sum_div]
  change (∑ e ∈ GraphY50.all C, f e.1*f e.2)/(2*m) ≤ _
  have hb : 0 < (B.card:ℝ) := by positivity
  field_simp
  linarith only [hr,congrArg (fun x => x*(B.card:ℝ)) hs]

theorem sum :
    ∑ e ∈ GraphY50.all C, exponent D m e ≤ surcharge (Fintype.card C) m B.card u - m := by
  have hb : 0 ≤ budget m := by
    have h := Real.log_nonneg (show 1 ≤ 2*(m:ℝ)+1 by linarith)
    exact add_nonneg zero_le_one h
  simp only [exponent,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,surcharge,
    ← Nat.cast_sum,DiagonalL50.pairs H]
  linarith only [diagonal H he hu hq hm,mul_le_mul_of_nonneg_right (ExponentL50.size C) hb]

end DiagonalQ50
#print axioms DiagonalQ50.sum
