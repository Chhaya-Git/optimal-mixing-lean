module
public import SlotsBF50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset

/-- A single good deal certifies an estimate for the entire fibre.
Fibres without a good deal need no estimate. -/
theorem sum_slices_div {E W : Type*} [Fintype E] [Fintype W] (w : E → W)
    (good : E → Prop) (allowed : W → Prop) (S : E → ℝ) (a C : ℝ)
    (ha : 0 < a) (hc : 0 ≤ C) (hs : ∀ e, 0 ≤ S e)
    (hg : ∀ e, good e → allowed (w e) ∧ a ≤ S e)
    (h : ∀ e, good e →
      (∑ u ∈ univ.filter (fun u => w u = w e), S u) ≤
        ((univ.filter (fun u => w u = w e)).card : ℝ) * C) :
    ((univ.filter good).card : ℝ) ≤
      ((univ.filter (fun u => allowed (w u))).card : ℝ) * C / a := by
  apply (le_div_iff₀ ha).mpr
  rw [← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
  rw [← sum_fiberwise _ w (fun _ => a), ← sum_fiberwise _ w (fun _ => C)]
  apply sum_le_sum
  intro i _
  by_cases hg₀ : ∃ e, good e ∧ w e = i
  · obtain ⟨e, he, rfl⟩ := hg₀
    have hall : (univ.filter (fun u => allowed (w u))).filter (fun u => w u = w e) =
        univ.filter (fun u => w u = w e) := by
      ext u
      simp only [mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp (fun hu => hu.symm ▸ (hg e he).1)
    rw [hall, sum_const C, nsmul_eq_mul]
    refine le_trans ?_ (h e he)
    apply le_trans (sum_le_sum (g := S) fun u hu => (hg u (mem_filter.mp (mem_filter.mp hu).1).2).2)
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩) (fun u _ _ => hs u)
  · have hempty : (univ.filter good).filter (fun u => w u = i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hg₀ ⟨u, (mem_filter.mp (mem_filter.mp hu).1).2, (mem_filter.mp hu).2⟩
    rw [hempty, sum_empty]
    exact sum_nonneg fun _ _ => hc

theorem sum_slices {E W : Type*} [Fintype E] [Fintype W] (w : E → W)
    (good : E → Prop) (allowed : W → Prop) (S : E → ℝ) (a C : ℝ)
    (ha : 0 < a) (hc : 0 ≤ C) (hs : ∀ e, 0 ≤ S e)
    (hg : ∀ e, good e → allowed (w e) ∧ a ≤ S e)
    (h : ∀ e, good e →
      (∑ u ∈ univ.filter (fun u => w u = w e), S u) ≤
        ((univ.filter (fun u => w u = w e)).card : ℝ) * C) :
    ((univ.filter good).card : ℝ) * a ≤
      ((univ.filter (fun u => allowed (w u))).card : ℝ) * C := by
  exact (le_div_iff₀ ha).mp (sum_slices_div w good allowed S a C ha hc hs hg h)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.sum_slices_div
#print axioms PaperB.Penalty87.sum_slices
