module
public import Uniform95
public import Users95
public import Test94
public import Neighbour94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

/-- Current use of colour i at x minus its probability after a full redraw there. -/
def col (G : Network V) (blank : C) (A : V → Finset C)
    (i : C) (x : V) (s : V → C) : ℝ :=
  ind (s x = i) - oneMean G blank A s x i

theorem col_bound (G : Network V) (blank : C) (A : V → Finset C)
    (i : C) (x : V) (s : V → C) : |col G blank A i x s| ≤ 1 := by
  have hp := (actual G blank A s).weight_nonneg x i
  have hu := (actual G blank A s).weight_le x i
  unfold col oneMean
  split
  · unfold ind
    split <;> rw [abs_le] <;> constructor <;> linarith
  · simp

theorem col_local {G : Network V} {s t : V → C} {x : V}
    (blank : C) (A : V → Finset C) (i : C) (he : agrees G s t x) :
    col G blank A i x s = col G blank A i x t := by
  have ht : (actual G blank A s).legal x = (actual G blank A t).legal x := by
    simp only [actual, he.1, he.options blank A]
  simp only [col, oneMean, Lists.weight, ht, he.flex blank A, he.1]

/-- Weights vanish outside the active set. On that set the redraw
probabilities are controlled by the actual users and the column deviation. -/
theorem col_implies {G : Network V} {ℓ : ℝ} (hu : ObserveU50.Classes G ℓ)
    (blank : C) (A : V → Finset C) (s : V → C) (hs : Admissible G blank A s)
    (h : ∀ i, |∑ x ∈ active s blank, col G blank A i x s| ≤ Fintype.card V*ℓ/exp ℓ) :
    columns (actual G blank A s) ℓ := by
  intro i
  have hc := active_users hu s blank hs.proper (active s blank)
    (fun _ hx => mem_active.mp hx) i
  have hd := (abs_le.mp (h i)).1
  simp only [col, sum_sub_distrib] at hd
  calc
    _ = ∑ x ∈ active s blank, (actual G blank A s).weight x i := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      have hf : x ∉ flexible G blank A s := fun ht => hx (mem_filter.mp ht).1
      simp [Lists.weight, hf]
    _ ≤ ∑ x ∈ active s blank, oneMean G blank A s x i :=
      sum_le_sum fun x _ => weight_le_mean G blank A s x i
    _ ≤ _ := by
      rw [div_eq_mul_inv] at hc hd ⊢
      linarith only [hc, hd]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.col_bound
#print axioms PaperB.Redraw93.col_local
#print axioms PaperB.Redraw93.col_implies
