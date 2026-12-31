module
public import DiagonalL50

@[expose] public section

/-! Total exponent for the unordered colour pairs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace ExponentL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open PairL50 LawL50

def exponent (D : Table C) (m : ℕ) (e : C × C) :=
  budget m - D e.1 e.2 + (cross D m e.1 e.2 - D e.1 e.2)

def extra (q m : ℕ) := (q:ℝ)^2 * budget m - m/(q:ℝ)

lemma size (C : Type*) [Fintype C] :
    ((GraphY50.all C).card:ℝ) ≤ (Fintype.card C:ℝ)^2 := by
  have h := card_le_univ (GraphY50.all C)
  rw [Fintype.card_prod,← pow_two] at h
  exact_mod_cast h

theorem sum (H : Profile D m) (hq : 0 < Fintype.card C) (hm : 0 < m) :
    ∑ e ∈ GraphY50.all C, exponent D m e ≤ extra (Fintype.card C) m - m := by
  have hb : 0 ≤ budget m := by
    have h := Real.log_nonneg (show 1 ≤ 2*(m:ℝ)+1 by linarith)
    exact add_nonneg zero_le_one h
  simp only [exponent,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,extra,
    ← Nat.cast_sum,DiagonalL50.pairs H]
  linarith only [DiagonalL50.diagonal H hq hm,mul_le_mul_of_nonneg_right (size C) hb]

end ExponentL50
#print axioms ExponentL50.sum
