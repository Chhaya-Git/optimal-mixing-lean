module
public import Single87
public import Mixed86

@[expose] public section

namespace PaperB.Penalty87

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An arbitrary initial vector of counts leaves just the names of R
whose counts are still zero. Draws outside R act as blanks. -/
theorem coverage_mixed_from (p : α → ℝ) (hp1 : ∑ i, p i = 1)
    (R : Finset α) (d : ℕ) (N : α → ℕ) :
    expect p d (fun c => if ∀ i ∈ R, 0 < c i then (1 : ℝ) else 0) N =
      PaperB.Draw84.mixed (∑ i ∈ R, p i)
        (List.replicate d (fun i : ↥R => p i.val))
        (univ.filter (fun i : ↥R => N i.val = 0)) := by
  let miss (c : α → ℕ) := univ.filter (fun i : ↥R => c i.val = 0)
  have hoff (c : α → ℕ) {a : α} (ha : a ∉ R) :
      miss (addLetter c a) = miss c := by
    ext i
    have hne : a ≠ i.val := fun e => ha (e.symm ▸ i.property)
    simp only [miss, mem_filter, addLetter_ne c hne]
  have hon (c : α → ℕ) (a : ↥R) :
      miss (addLetter c a.val) = (miss c).erase a := by
    ext i
    by_cases hi : i = a
    · subst i
      simp [miss, addLetter_self]
    · have hne : a.val ≠ i.val := fun e => hi (Subtype.ext e.symm)
      simp [miss, mem_erase, hi, addLetter_ne c hne]
  induction d generalizing N with
  | zero =>
    have hzero : (∀ i ∈ R, 0 < N i) ↔ miss N = ∅ := by
      constructor
      · intro h
        exact eq_empty_of_forall_notMem (fun i hi =>
          (Nat.ne_of_gt (h i.val i.property)) (mem_filter.mp hi).2)
      · intro h i hi
        apply Nat.pos_of_ne_zero
        intro hz
        have hm : (⟨i,hi⟩ : ↥R) ∈ miss N := mem_filter.mpr ⟨mem_univ _, hz⟩
        rw [h] at hm
        exact notMem_empty _ hm
    rw [expect, List.replicate_zero, PaperB.Draw84.mixed, if_congr hzero rfl rfl]
  | succ d ih =>
    have hmass : ∑ i ∈ Rᶜ, p i = 1 - ∑ i ∈ R, p i :=
      eq_sub_of_add_eq ((sum_compl_add_sum R p).trans hp1)
    rw [expect, List.replicate_succ, PaperB.Draw84.mixed, ← sum_compl_add_sum R]
    simp only [ih]
    let H := PaperB.Draw84.mixed (∑ i ∈ R, p i) (List.replicate d (fun i : ↥R => p i.val))
    change (∑ i ∈ Rᶜ, p i * H (miss (addLetter N i))) +
        (∑ i ∈ R, p i * H (miss (addLetter N i))) =
      (1 - ∑ i ∈ R, p i) * H (miss N) + ∑ i : ↥R, p i.val * H ((miss N).erase i)
    congr 1
    · rw [← hmass, Finset.sum_mul]
      exact sum_congr rfl (fun i hi => by rw [hoff N (mem_compl.mp hi)])
    · rw [← sum_coe_sort R]
      exact sum_congr rfl (fun i _ => by rw [hon N i])

/-- The coverage event from zero counts is the mixed-draw recursion
on the full subtype of required names. -/
theorem coverage_mixed (p : α → ℝ) (hp1 : ∑ i, p i = 1) (R : Finset α) (d : ℕ) :
    expect p d (fun N => if ∀ i ∈ R, 0 < N i then (1 : ℝ) else 0) 0 =
      PaperB.Draw84.mixed (∑ i ∈ R, p i) (List.replicate d (fun i : ↥R => p i.val)) univ := by
  simpa using coverage_mixed_from p hp1 R d 0

end PaperB.Penalty87
#print axioms PaperB.Penalty87.coverage_mixed_from
#print axioms PaperB.Penalty87.coverage_mixed
