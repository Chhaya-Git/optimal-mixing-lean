module
public import EmptyO50

@[expose] public section

/-! A product bound for the Laplace transform of the number of unobserved colours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace LaplaceO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

open DrawO50 AvoidO50 EmptyO50

def test (s : ℝ) (A : Finset C) (r : I → C) := ∏ i ∈ A, penalty s i r

variable {A : Finset C} {p : C → ℝ}

omit [Fintype C] in
lemma positive (s : ℝ) (i : C) (r : I → C) : 0 ≤ penalty s i r := by
  unfold penalty
  split <;> positivity

omit [Fintype C] in
lemma compare (hs : 0 ≤ s) (hi : i ≠ j) (r : I → C) (x : I) (c : C) :
    penalty s j (Function.update r x i) ≤ penalty s j (Function.update r x c) := by
  have he : noneAt j univ (Function.update r x c) → noneAt j univ (Function.update r x i) := by
    intro h y hy
    by_cases hx : y=x
    · rw [hx,Function.update_self]; exact hi
    rw [Function.update_of_ne hx]
    simpa [Function.update_of_ne hx] using h y hy
  unfold penalty
  split_ifs <;> first | exact le_rfl | exact exp_le_one_iff.mpr (neg_nonpos.mpr hs) | tauto

omit [Fintype C] in
lemma minimal (hs : 0 ≤ s) (hi : i ∉ A) : AvoidO50.minimal i (test (I:=I) s A) := by
  intro x r c
  exact prod_le_prod₀ (fun j _ => positive _ j _) (fun j hj =>
    compare hs (fun h : i=j => hi (h.symm ▸ hj)) r x c)

theorem bound (h : Law p) (hs : 0 ≤ s) (A : Finset C) :
    E p (test (I:=I) s A) ≤
      exp (-(1-exp (-s)) * ∑ i ∈ A, (1-p i)^Fintype.card I) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : test (C:=C) (I:=I) s ∅ = fun _ => 1 := by funext r; simp [test]
    rw [he,DrawO50.total h,sum_empty,mul_zero,exp_zero]
  | @insert i A hi ih =>
    have ht : test (I:=I) s (insert i A) = fun r => penalty s i r * test s A r :=
      funext fun _ => prod_insert hi
    rw [ht,sum_insert hi,mul_add,exp_add]
    refine (laplace h (minimal hs hi) hs).trans ?_
    refine mul_le_mul ?_ ih (sum_nonneg fun r _ =>
      mul_nonneg (DrawO50.positive h _) (prod_nonneg fun j _ => positive _ j _)) (exp_pos _).le
    linarith only [add_one_le_exp (-(1-exp (-s))*(1-p i)^Fintype.card I)]

end LaplaceO50
#print axioms LaplaceO50.bound
