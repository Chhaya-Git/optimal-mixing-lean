module
public import IteratePair112
public import DropScale112

@[expose] public section

/-! Specialize the finite comparison to the parameters of the isolation
argument. All required rows and columns have uniform mass up to tol q. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d n : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}
variable {ℓ r u : ℝ} {b : Cell q}

namespace Scale

private theorem budget_iterate112 (S : Scale n q ℓ r) :
    ∃ N : ℕ, 128*ℓ ≤ N ∧ ((K112 q ℓ)^2)^N * (K112 q ℓ)^8 ≤ 1+tol q/4 := by
  obtain ⟨N,h,h'⟩ := S.draw_number112
  exact ⟨N,h,by linarith only [S.k_growth112 h',S.tol_bounds.1]⟩

/-- Conditioning away up to eight required lines costs a factor
1 + tol(q)/2 without changing the number of draws. -/
theorem delete_many112 (S : Scale n q ℓ r) (ht : Law t) (hd : d ≤ n) (hd' : n ≤ d+4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hA : A ⊆ I) (hB : B ⊆ J) (hcount : A.card+B.card ≤ 8) :
    0 < blockMass111 t A B ∧
    covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) ≤
      (1+tol q/2)*covChance111 t d I J := by
  obtain ⟨N,hN,hK⟩ := S.budget_iterate112
  exact (S.drop112 ht hd hd' hi hj).delete_many ht S.k_ge112 S hd hN hK hcount
    (fun i h => hi i (hA h)) (fun j h => hj j (hB h))

theorem delete_pair112 (S : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    DeletePair111 d I J t 2 := by
  obtain ⟨N,hN,hK⟩ := S.budget_iterate112
  exact (S.drop112 ht (show d ≤ d+2 by omega) (by omega) hi hj).delete_pair
    ht S.k_ge112 S hN hK hi hj

/-- The comparison field of SmallInput111 along the entire interpolation. -/
theorem compare112 (S : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, DeletePair111 d I J (mix111 t u) 2 := by
  intro u hu
  refine S.delete_pair112 (mix_law111 ht hu) ?_ ?_
  · rw [row_mix111 ht]
    exact hi
  rw [col_mix111 ht]
  exact hj

/-- The derivative contribution of a retained cell. -/
theorem pattern112 (S : Scale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
      (1+tol q)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
        covChance111 (mix111 t u) (d+1) I J := by
  obtain ⟨N,hN,hK⟩ := S.budget_iterate112
  have H : Drop112 d (mix111 t u) I J (K112 q ℓ) := by
    refine S.drop112 (mix_law111 ht hu) (by omega) (by omega) ?_ ?_
    · rw [row_mix111 ht]
      exact hi
    rw [col_mix111 ht]
    exact hj
  exact H.pattern S ht hu S.k_ge112 hK (by linarith only [hN,S.lp]) hb hI hJ

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.delete_many112
#print axioms PaperB.Overlap107.Scale.delete_pair112
#print axioms PaperB.Overlap107.Scale.compare112
#print axioms PaperB.Overlap107.Scale.pattern112
