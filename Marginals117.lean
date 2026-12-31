module
public import RepeatLaw116
public import Specific117
public import Covariance117

@[expose] public section

/-! The moment calculation at the uniform one-colouring profile. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ}

theorem one_marginal117 (hq : 3 ≤ q) (hd : q-1 ≤ d) (a : Fin q)
    (i : Fin d) (b : Fin q) :
    (∑ z, if z i = b then oneWord114 d a z else 0) =
      if b ∈ oneN117 a then 1/((q:ℝ)-1) else 0 := by
  simp only [one_mem117]
  by_cases h : b = a
  · subst b
    rw [ite_eq_right (not_not.mpr rfl)]
    refine sum_eq_zero fun z _ => ?_
    by_cases hz : z i = a
    · have hbad : ¬validOne114 a z := fun h => (h.1 i) hz
      rw [ite_eq_left hz,oneWord114,ite_eq_right hbad]
    exact ite_eq_right hz
  rw [ite_eq_left h,first_letter116 hq hd h]

theorem two_marginal117 (hq : 3 ≤ q) (hd : q-1 ≤ d) (a : Fin q)
    (i j : Fin d) (hne : i ≠ j) (b c : Fin q) :
    (∑ z, if z i = b ∧ z j = c then oneWord114 d a z else 0) =
      if b ∈ oneN117 a ∧ c ∈ oneN117 a then
        jump116 (theta116 d (q-1)) b c / ((q:ℝ)-1) else 0 := by
  simp only [one_mem117]
  by_cases h : b ≠ a ∧ c ≠ a
  · rw [ite_eq_left h,two_letters116 hq hd h.1 c hne,edge116 _ h.1 h.2]
  rw [ite_eq_right h]
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : z i = b ∧ z j = c
  · have hbad : ¬validOne114 a z := fun hv => h
      ⟨hz.1 ▸ hv.1 i,hz.2 ▸ hv.1 j⟩
    rw [ite_eq_left hz,oneWord114,ite_eq_right hbad]
  exact ite_eq_right hz

theorem one_second117 (hq : 3 ≤ q) (hd : q-1 ≤ d) (u : Fin q → Fin q → ℝ) :
    (∑ a, ∑ z, oneWord114 d a z * (∑ i, u a (z i))^2) =
      (d:ℝ)/((q:ℝ)-1) * varForm117 oneN117 (jump116 (theta116 d (q-1))) d u := by
  unfold varForm117 normSq117 slotForm117
  rw [mul_sum,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun a _ => covariance117 (by omega) (one_marginal117 hq hd a)
    (two_marginal117 hq hd a) (u a)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_marginal117
#print axioms PaperB.Overlap107.two_marginal117
#print axioms PaperB.Overlap107.one_second117
