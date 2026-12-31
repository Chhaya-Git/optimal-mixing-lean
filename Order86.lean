module
public import Mixed86

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Requiring more labels can only decrease the coverage probability. -/
private theorem mixed_antitone {z : ℝ} (hz : z ≤ 1) (ws : List (α → ℝ))
    (hw : ∀ w ∈ ws, ∀ i, 0 ≤ w i) {S T : Finset α} (h : S ⊆ T) :
    mixed z ws T ≤ mixed z ws S := by
  induction ws generalizing S T with
  | nil =>
    by_cases ht : T = ∅
    · have hs : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact notMem_empty i (ht ▸ h hi)
      simp [ht, hs]
    · simp only [mixed, ite_eq_right ht]
      split <;> simp
  | cons w ws ih =>
    have ht : ∀ v ∈ ws, ∀ i, 0 ≤ v i := fun v hv => hw v (List.mem_cons_of_mem w hv)
    rw [mixed, mixed]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih ht h) (sub_nonneg.mpr hz))
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih ht (erase_subset_erase k h))
        (hw w (by simp) k))

/-- If every trial favours j over i, waiving the requirement to hit i
is at least as helpful as waiving the requirement to hit j. -/
theorem mixed_order {z : ℝ} (hz : z ≤ 1) (ws : List (α → ℝ))
    (hw : ∀ w ∈ ws, ∀ i, 0 ≤ w i) (S : Finset α) (i j : α)
    (hi : i ∈ S) (hj : j ∈ S) (hle : ∀ w ∈ ws, w i ≤ w j) :
    mixed z ws (S.erase j) ≤ mixed z ws (S.erase i) := by
  by_cases hij : i = j
  · subst j
    exact le_rfl
  induction ws generalizing S with
  | nil =>
    have hm : i ∈ S.erase j := mem_erase.mpr ⟨hij, hi⟩
    have hn : j ∈ S.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
    simp [mixed, ne_empty_of_mem hm, ne_empty_of_mem hn]
  | cons w ws ih =>
    have hw₀ := hw w (by simp)
    have ht : ∀ v ∈ ws, ∀ k, 0 ≤ v k := fun v hv => hw v (List.mem_cons_of_mem w hv)
    have ho : ∀ v ∈ ws, v i ≤ v j := fun v hv => hle v (List.mem_cons_of_mem w hv)
    have htail := ih ht S hi hj ho
    have hju : j ∈ (univ : Finset α).erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩
    have hsplit (T : Finset α) :
        (∑ k, w k * mixed z ws (T.erase k)) =
        (w i * mixed z ws (T.erase i) + w j * mixed z ws (T.erase j)) +
          ∑ k ∈ (univ.erase i).erase j, w k * mixed z ws (T.erase k) := by
      let f := fun k => w k * mixed z ws (T.erase k)
      rw [add_assoc, add_sum_erase _ f hju, add_sum_erase _ f (mem_univ i)]
    rw [mixed, mixed, hsplit, hsplit]
    refine add_le_add (mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hz)) (add_le_add ?_ ?_)
    · rw [erase_idem, erase_idem, erase_right_comm (a := j) (b := i)]
      have hboth := mixed_antitone hz ws ht (erase_subset j (S.erase i))
      have hgap := mul_nonneg (sub_nonneg.mpr (hle w (by simp))) (sub_nonneg.mpr hboth)
      linarith only [hgap, mul_le_mul_of_nonneg_left htail (hw₀ j)]
    · refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw₀ k)
      obtain ⟨hkj, hk⟩ := mem_erase.mp hk
      have hki := (mem_erase.mp hk).1
      rw [erase_right_comm (a := j) (b := k), erase_right_comm (a := i) (b := k)]
      exact ih ht (S.erase k) (mem_erase.mpr ⟨hki.symm, hi⟩)
        (mem_erase.mpr ⟨hkj.symm, hj⟩) ho

#print axioms PaperB.Draw84.mixed_order
end PaperB.Draw84
