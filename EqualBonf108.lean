module
public import EqualTwo108

@[expose] public section

/-! A two-term inclusion–exclusion inequality with ordered pairs.
Each missing column beyond the first is charged to one pair. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ}

def allRows (i : Fin q) (z : Fin d → Cell q) :=
  rowEvent (univ.erase i) 0 z

def rowsWithout (i : Fin q) (B : Finset (Fin q)) (z : Fin d → Cell q) :=
  allRows i z ∧ missCols B z

theorem weight_nn (ht : Law t) (E : (Fin d → Cell q) → Prop) (z : Fin d → Cell q) :
    0 ≤ wordWeight E t z := by
  unfold wordWeight
  split
  · exact prod_nonneg fun _ _ => ht.nn _
  · exact le_rfl

theorem weight_sub (ht : Law t) {E F : (Fin d → Cell q) → Prop} (z : Fin d → Cell q)
    (h : E z → F z) : wordWeight E t z ≤ wordWeight F t z := by
  by_cases he : E z
  · rw [wordWeight,wordWeight,ite_eq_left he,ite_eq_left (h he)]
  rw [wordWeight,ite_eq_right he]
  exact weight_nn ht F z

private theorem bonf_word (ht : Law t) (i : Fin q) (z : Fin d → Cell q) :
    wordWeight (valid (i,i)) t z +
    (∑ j ∈ univ.erase i, wordWeight (rowsWithout i {j}) t z) ≤
    wordWeight (allRows i) t z +
    (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      wordWeight (rowsWithout i {j,k}) t z) := by
  by_cases h : ∃ k ∈ univ.erase i, rowsWithout i {k} z
  · obtain ⟨k,hk,h₀⟩ := h
    have hn : ¬ valid (i,i) z := by
      intro hv
      obtain ⟨l,hl⟩ := hv.2.2 k (mem_erase.mp hk).1
      exact h₀.2 l (by simp [hl])
    have ha (j : Fin q) :
        wordWeight (rowsWithout i {j}) t z ≤
          (if k = j then wordWeight (allRows i) t z else 0) +
          (∑ l ∈ (univ.erase i).erase j, wordWeight (rowsWithout i {j,l}) t z) := by
      by_cases e : k = j
      · rw [ite_eq_left e]
        exact (weight_sub ht z (fun h => h.1)).trans
          (le_add_of_nonneg_right (sum_nonneg (fun _ _ => weight_nn ht _ z)))
      rw [ite_eq_right e,zero_add]
      refine le_trans ?_ (single_le_sum (f:=fun l => wordWeight (rowsWithout i {j,l}) t z)
        (fun _ _ => weight_nn ht _ z) (mem_erase.mpr ⟨e,hk⟩))
      refine weight_sub ht z fun h => ⟨h.1,fun l hl => ?_⟩
      rcases mem_insert.mp hl with hj|hk
      · exact h.2 l (mem_singleton.mpr hj)
      exact h₀.2 l hk
    have H := sum_le_sum (s:=univ.erase i) fun j _ => ha j
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hk] at H
    rw [wordWeight,ite_eq_right hn,zero_add]
    exact H
  push Not at h
  have hz := sum_eq_zero (s:=univ.erase i)
    (f:=fun j => wordWeight (rowsWithout i {j}) t z)
    (fun j hj => ite_eq_right (h j hj))
  rw [hz,add_zero]
  refine (weight_sub ht z (E:=valid (i,i)) (F:=allRows i) ?_).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nn ht _ z))
  exact fun hv j hj => Or.inr (hv.2.1 j (mem_erase.mp hj).1)

theorem row_bonferroni (ht : Law t) (d : ℕ) (i : Fin q) :
    chance (d:=d) (valid (i,i)) t +
    (∑ j ∈ univ.erase i, chance (d:=d) (rowsWithout i {j}) t) ≤
    rowHit t d (univ.erase i) +
    (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      chance (d:=d) (rowsWithout i {j,k}) t) := by
  have h := sum_le_sum (s:=univ) fun z _ => bonf_word (d:=d) ht i z
  rw [sum_add_distrib,sum_add_distrib,
    sum_comm (f:=fun z j => wordWeight (d:=d) (rowsWithout i {j}) t z),
    sum_comm (f:=fun z j => ∑ k ∈ (univ.erase i).erase j,
      wordWeight (d:=d) (rowsWithout i {j,k}) t z)] at h
  have he (j : Fin q) :
      (∑ z, ∑ k ∈ (univ.erase i).erase j, wordWeight (d:=d) (rowsWithout i {j,k}) t z) =
      ∑ k ∈ (univ.erase i).erase j, chance (d:=d) (rowsWithout i {j,k}) t := by
    rw [sum_comm]
    rfl
  simp_rw [he] at h
  exact h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_bonferroni
