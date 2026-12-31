module
public import Insert87

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Finset Real

/-- A required colour contributes zero if absent. A penalised colour
appearing exactly once contributes its mean multiplicative weight.
All colours appearing at least twice have weight one. -/
def weight (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 - a else 1

theorem weight_nonneg {a : ℝ} (ha : a ≤ 1) (n : ℕ) : 0 ≤ weight a n := by
  unfold weight
  split_ifs <;> linarith

theorem weight_mono {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : Monotone (weight a) := by
  intro m n h
  unfold weight
  split_ifs <;> first | omega | linarith

variable {α : Type*}
def otherWeight (a : α → ℝ) (S : Finset α) (N : α → ℕ) :=
  ∏ j ∈ S, weight (a j) (N j)

theorem other_nonneg {a : α → ℝ} (ha : ∀ i, a i ≤ 1)
    (S : Finset α) (N : α → ℕ) : 0 ≤ otherWeight a S N :=
  prod_nonneg (fun j _ => weight_nonneg (ha j) (N j))

theorem other_mono {a : α → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (S : Finset α) : Monotone (otherWeight a S) := by
  intro N M hl
  exact prod_le_prod₀ (fun j _ => weight_nonneg (ha j).2 (N j))
    (fun j _ => weight_mono (ha j).1 (ha j).2 (hl j))

variable [DecidableEq α]
theorem other_ignore (a : α → ℝ) (S : Finset α) (i : α) (N M : α → ℕ)
    (h : ∀ j, j ≠ i → N j = M j) :
    otherWeight a (S.erase i) N = otherWeight a (S.erase i) M := by
  apply prod_congr rfl
  intro j hj
  rw [h j (mem_erase.mp hj).1]

theorem factor_insertion (a : α → ℝ) (S : Finset α) (i : α)
    (hi : i ∈ S) (N : α → ℕ) :
    otherWeight a S N =
      (if N i = 0 then 0 else otherWeight a (S.erase i) N) -
      a i * (if N i = 1 then otherWeight a (S.erase i) N else 0) := by
  unfold otherWeight
  rw [← mul_prod_erase S (fun j => weight (a j) (N j)) hi]
  unfold weight
  split_ifs <;> first | omega | ring

end PaperB.Penalty87
#print axioms PaperB.Penalty87.other_mono
#print axioms PaperB.Penalty87.factor_insertion
