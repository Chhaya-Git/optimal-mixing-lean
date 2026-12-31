module
public import One112
public import Missing112

@[expose] public section

/-! The same number of ordinary draws works for every subset. Each step
only invokes the growth bound for a strictly smaller requirement set. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {N : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {K : ℝ}

theorem row_step112 (ht : Law t) (hk : 0 ≤ K) {i : Fin q} (hi : i ∈ I)
    (hr : CanDrop112 d N K (lineRow t i)) (prev : Drop112 d t (I.erase i) J K) :
    covChance111 t d (I.erase i) J ≤ K * covChance111 t d I J := by
  have h := insert_req112 (I:=I) (J:=J) (A:={i}) (B:=∅) ht hk
    (singleton_subset_iff.mpr hi) (empty_subset _) hr (by simp [blockMass111])
  simp only [sdiff_singleton_eq_erase,sdiff_empty] at h
  exact h (miss_row112 d hi) prev

theorem col_step112 (ht : Law t) (hk : 0 ≤ K) {i : Fin q} (hi : i ∈ J)
    (hc : CanDrop112 d N K (lineCol t i)) (prev : Drop112 d t I (J.erase i) K) :
    covChance111 t d I (J.erase i) ≤ K * covChance111 t d I J := by
  have h := insert_req112 (I:=I) (J:=J) (A:=∅) (B:={i}) ht hk
    (empty_subset _) (singleton_subset_iff.mpr hi) hc (by simp [blockMass111])
  simp only [sdiff_singleton_eq_erase,sdiff_empty] at h
  exact h (miss_col112 d hi) prev

theorem drop_induction112 (ht : Law t) (hk : 1 ≤ K)
    (hr : ∀ i ∈ I, CanDrop112 d N K (lineRow t i))
    (hc : ∀ j ∈ J, CanDrop112 d N K (lineCol t j)) : Drop112 d t I J K := by
  have hk' : 0 ≤ K := zero_le_one.trans hk
  suffices aux : ∀ n : ℕ, ∀ A B : Finset (Fin q), A ⊆ I → B ⊆ J →
      A.card+B.card = n → Drop112 d t A B K from aux _ I J Subset.rfl Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B ha hb hn U V hu hv
    have hu' := card_le_card hu
    have hv' := card_le_card hv
    have hm := le_mul_of_one_le_left (cov_nn111 ht d U V) hk
    constructor
    · intro i
      by_cases hi : i ∈ U
      · refine row_step112 ht hk' hi (hr i (ha (hu hi))) ?_
        refine ih ((U.erase i).card+V.card) ?_ _ _ ((erase_subset i U).trans (hu.trans ha))
          (hv.trans hb) rfl
        have hl := card_erase_lt_of_mem hi
        omega
      rw [erase_eq_of_notMem hi]
      exact hm
    intro j
    by_cases hj : j ∈ V
    · refine col_step112 ht hk' hj (hc j (hb (hv hj))) ?_
      refine ih (U.card+(V.erase j).card) ?_ _ _ (hu.trans ha)
        ((erase_subset j V).trans (hv.trans hb)) rfl
      have hl := card_erase_lt_of_mem hj
      omega
    rw [erase_eq_of_notMem hj]
    exact hm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_step112
#print axioms PaperB.Overlap107.col_step112
#print axioms PaperB.Overlap107.drop_induction112
