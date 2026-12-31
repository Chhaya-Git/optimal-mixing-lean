module
public import Kernel131

@[expose] public section

/-! The sum over labels on a directed cycle is exactly a matrix trace. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1700000

theorem path131 {S : Type} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ)
    (j : ℕ) (x y : S) :
    (∑ z : Fin j → S, ∏ i : Fin (j+1), T (@Fin.cons j (fun _ => S) x z i) (@Fin.snoc j (fun _ => S) z y i)) =
      (T^(j+1)) x y := by
  induction j generalizing x with
  | zero =>
    simp [Fin.snoc_zero]
  | succ j ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (n:=j) (fun _ => S)), Fintype.sum_prod_type,
        pow_succ' T (j+1), Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [←ih a, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have he : (Fin.consEquiv (n:=j) (fun _ => S)) (a,z) = @Fin.cons j (fun _ => S) a z := rfl
    rw [he,←Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem trace131 {S : Type} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ) (j : ℕ) :
    (∑ z : Fin (j+1) → S, ∏ i, T (z i) (z (i+1))) = (T^(j+1)).trace := by
  change _ = ∑ x, (T^(j+1)) x x
  rw [←Equiv.sum_comp (Fin.consEquiv (n:=j) (fun _ => S)), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [←path131]
  refine sum_congr rfl fun z _ => prod_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply]
  congr 1
  cases i using Fin.lastCases with
  | last =>
    have he : Fin.last j + 1 = 0 := by
      rw [← Fin.natCast_eq_last, ← Nat.cast_succ]
      simp
    rw [he,Fin.cons_zero,Fin.snoc_last]
  | cast i =>
    rw [Fin.coeSucc_eq_succ,Fin.cons_succ,Fin.snoc_castSucc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.path131
#print axioms PaperB.Overlap107.trace131
