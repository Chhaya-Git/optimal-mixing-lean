module
public import Kernel131

@[expose] public section

/-! Each ordered pair of distinct ports at the flat reference law reads
the same two-letter transition, including the forbidden input labels. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

private theorem read_reference131 {d q : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d)
    (u : Bool ↪ Fin d) (a b : Cell q) :
    (∑ w : marked118 (Fin q) d, if reads131 w u a b then
        oneFlat114 q w.1 * oneWord114 d w.1 w.2 else 0) =
      1/(q:ℝ) * (trans116 q (theta116 d (q-1)) a b / ((q:ℝ)-1)) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · by_cases hk : k = j
    · subst k
      by_cases hi : i = j
      · subst i
        rw [diagonal116,zero_div,mul_zero]
        refine sum_eq_zero fun z _ => ?_
        by_cases hz : validOne114 j z
        · simp [reads131,hz.1 (u false)]
        simp [oneWord114,hz]
      have hu : u false ≠ u true := fun h => Bool.false_ne_true (u.injective h)
      rw [←two_letters116 hq hd hi l hu,mul_sum]
      exact sum_congr rfl fun z _ => by simp [reads131,oneFlat114,mul_ite]
    simp [broken116 _ _ _ hk,reads131,Ne.symm hk]
  intro a _ ha
  simp [reads131,ha]

theorem reference131 {d q : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d) (a b : Cell q) :
    kernel131 (oneFlat114 q, oneWord114 d) a b =
      ((d:ℝ)*(d-1) / mOne117 q) * trans116 q (theta116 d (q-1)) a b := by
  have h : d.descFactorial 2 = d*(d-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm]
  unfold kernel131
  simp only [read_reference131 hq hd]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,
    Fintype.card_bool,Fintype.card_fin,h,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_one,mOne117]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reference131
