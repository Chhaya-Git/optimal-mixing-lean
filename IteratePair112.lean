module
public import IterateBlock112
public import SmallPair111

@[expose] public section

/-! The conditional probability comparison for arbitrary subsets of up
to eight excluded lines, including the two-row and two-column pattern.
The argument never divides by a coverage probability. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d n N : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}
variable {K ℓ r : ℝ}

/-- The excluded sets and the dropped requirements need not be the same.
The former need only have small total mass. -/
theorem Drop112.delete_general (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : Scale n q ℓ r) (hd : d ≤ n)
    (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hloss : 1-blockMass111 t A B ≤ 24/(q:ℝ))
    {C D : Finset (Fin q)} (hcount : C.card+D.card ≤ 8) :
    0 < blockMass111 t A B ∧
    covChance111 (blockLaw111 t A B) d (I \ C) (J \ D) ≤
      (1+tol q/2)*covChance111 t d I J := by
  obtain ⟨hz,he⟩ := S.delete_failure112 hd hN hloss
  have hmore := H.more_many ht hk hbudget hcount
  exact ⟨hz,S.delete_slack112 (cov_nn111 ht d I J) he
    ((block_extra111 ht hz (I \ C) (J \ D) d N).trans hmore)⟩

theorem Drop112.delete_many (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : Scale n q ℓ r) (hd : d ≤ n)
    (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hcount : A.card+B.card ≤ 8)
    (hA : ∀ i ∈ A, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hB : ∀ j ∈ B, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    0 < blockMass111 t A B ∧
    covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) ≤
      (1+tol q/2)*covChance111 t d I J :=
  H.delete_general ht hk S hd hN hbudget (S.block_loss112 ht hcount hA hB) hcount

theorem Drop112.delete_pair_sharp (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : Scale (d+2) q ℓ r) (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    DeletePair111 d I J t (1+tol q/2) := by
  intro A B hA hB ha hb
  obtain ⟨hz,h⟩ := H.delete_many ht hk S (by omega) hN hbudget
    (A:=A) (B:=B) (by omega) (fun i h => hi i (hA h)) (fun j h => hj j (hB h))
  have hn : 0 ≤ 1+tol q/2 := by linarith only [S.tol_bounds.1]
  exact ⟨hz,h.trans (mul_le_mul_of_nonneg_left
    (cov_steps111 ht I J (show d ≤ d+2 by omega)) hn)⟩

theorem Drop112.delete_pair (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : Scale (d+2) q ℓ r) (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    DeletePair111 d I J t 2 := by
  intro A B hA hB ha hb
  obtain ⟨hz,h⟩ := H.delete_pair_sharp ht hk S hN hbudget hi hj A B hA hB ha hb
  have hh : 1+tol q/2 ≤ 2 := by linarith only [S.tol_bounds.2.1]
  exact ⟨hz,h.trans (mul_le_mul_of_nonneg_right hh (cov_nn111 ht _ _ _))⟩

/-- Uniform version for the interpolation used by SmallInput111.compare. -/
theorem Scale.delete_pairs112 (S : Scale (d+2) q ℓ r) (ht : Law t) (hk : 1 ≤ K)
    (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (drop : ∀ u ∈ Set.Icc (0:ℝ) 1, Drop112 d (mix111 t u) I J K) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, DeletePair111 d I J (mix111 t u) 2 := by
  intro u hu
  refine (drop u hu).delete_pair (mix_law111 ht hu) hk S hN hbudget ?_ ?_
  · rw [row_mix111 ht]; exact hi
  rw [col_mix111 ht]
  exact hj

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Drop112.delete_general
#print axioms PaperB.Overlap107.Drop112.delete_many
#print axioms PaperB.Overlap107.Drop112.delete_pair_sharp
#print axioms PaperB.Overlap107.Drop112.delete_pair
#print axioms PaperB.Overlap107.Scale.delete_pairs112
