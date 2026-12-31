module
public import Cells107
public import RowEntropy107
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! Relabel the columns by extending the partial matching of large cells.
Both projections of the set of large cells are injective. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1200000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}

def permuteCols (x : Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) (i j : Fin q) :=
  x i (σ j)

def Aligned (x : Fin q → Fin q → ℝ) : Prop :=
  ∀ i j, 99/100 ≤ R x i j → i = j

private theorem unique_high (u : Fin q → ℝ) (hn : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    {i j : Fin q} (hi : 99/100 ≤ u i) (hj : 99/100 ≤ u j) : i = j := by
  by_contra h
  have h₀ := sum_le_sum_of_subset_of_nonneg (f:=u) (subset_univ ({i,j} : Finset (Fin q)))
    (fun a _ _ => hn a)
  rw [sum_pair h,hs] at h₀
  linarith only [hi,hj,h₀]

theorem matching_perm (H : Balanced x) :
    ∃ σ : Equiv.Perm (Fin q), ∀ i j, 99/100 ≤ R x i j → σ i = j := by
  let M := {p : Fin q × Fin q // 99/100 ≤ R x p.1 p.2}
  have hq : (q:ℝ) ≠ 0 := by linarith only [size H]
  have hr (i : Fin q) : ∑ j, R x i j = 1 := by
    unfold R
    rw [← mul_sum,H.row,mul_div_cancel₀ _ hq]
  have hc (j : Fin q) : ∑ i, R x i j = 1 := by
    unfold R
    rw [← mul_sum,H.col,mul_div_cancel₀ _ hq]
  have hp (i j : Fin q) : 0 ≤ R x i j := mul_nonneg (Nat.cast_nonneg _) (H.nn i j)
  have hf : Function.Injective (fun p : M => p.val.1) := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ (he : i = k)
    subst k
    exact Subtype.ext (Prod.ext rfl (unique_high _ (hp i) (hr i) hi hk))
  have hg : Function.Injective (fun p : M => p.val.2) := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ (he : j = l)
    subst l
    exact Subtype.ext (Prod.ext (unique_high _ (fun i => hp i j) (hc j) hi hk) rfl)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  exact ⟨σ, fun i j hij => hσ ⟨(i,j),hij⟩⟩

theorem balanced_permute (H : Balanced x) (σ : Equiv.Perm (Fin q)) :
    Balanced (permuteCols x σ) where
  large := H.large
  nn i j := H.nn i (σ j)
  row i := (Equiv.sum_comp σ (x i)).trans (H.row i)
  col j := H.col (σ j)

theorem dev_permute (x : Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    dev (permuteCols x σ) = dev x :=
  sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => ((q:ℝ)*x i j - 1/q)^2)

theorem info_permute (x : Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    info (permuteCols x σ) = info x := by
  unfold info
  exact congrArg (fun z => 2 * log (q:ℝ) + z)
    (sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => x i j * log (x i j)))

theorem J_permute (x : Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    J (permuteCols x σ) = J x := by
  refine filter_congr (fun i _ => ?_)
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨σ j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨σ.symm j, by simpa only [R,permuteCols,σ.apply_symm_apply] using hj⟩

theorem Aligned.diagonal (h : Aligned x) (i : Fin q) :
    i ∈ J x ↔ 99/100 ≤ R x i i := by
  simp only [J,mem_filter,mem_univ,true_and,matched]
  constructor
  · rintro ⟨j,hj⟩
    obtain rfl := h i j hj
    exact hj
  exact fun hi => ⟨i,hi⟩

theorem align (H : Balanced x) :
    ∃ σ : Equiv.Perm (Fin q),
      Balanced (permuteCols x σ) ∧ Aligned (permuteCols x σ) ∧
      dev (permuteCols x σ) = dev x ∧ info (permuteCols x σ) = info x ∧
      J (permuteCols x σ) = J x := by
  obtain ⟨σ,hσ⟩ := matching_perm H
  exact ⟨σ,balanced_permute H σ,fun i j h => σ.injective (hσ i (σ j) h),
    dev_permute x σ,info_permute x σ,J_permute x σ⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.matching_perm
#print axioms PaperB.Overlap107.Aligned.diagonal
#print axioms PaperB.Overlap107.align
