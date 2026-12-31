module
public import PredictS50

@[expose] public section

/-! A selected test can be active only if the colour is exceptional
and the coarse short-list count is moderate. Both cutoffs have a
transition interval of width at least half the fine scale. -/
noncomputable section
open scoped Classical
open Finset Real
namespace GateS50
set_option maxHeartbeats 1300000
variable {a b e m m' t t' : ℝ}

def gate (a b m t : ℝ) := max 0 (min (a/2) (min (m-a/2) (2*b-t))) / (a/2)

lemma unit (ha : 0 < a) (b m t : ℝ) : 0 ≤ gate a b m t ∧ gate a b m t ≤ 1 :=
  ⟨div_nonneg (le_max_left _ _) (by positivity),
    (div_le_one (by positivity)).mpr (max_le (by positivity) (min_le_left _ _))⟩

lemma active (ha : 0 < a) (h : 0 < gate a b m t) : a/2 < m ∧ t < 2*b := by
  rw [gate,lt_div_iff₀ (by positivity),zero_mul,lt_max_iff] at h
  have hp := (lt_min_iff.mp (h.resolve_left (lt_irrefl _))).2
  rw [lt_min_iff] at hp
  constructor <;> linarith

lemma one (ha : 0 < a) (hb : a ≤ b) (hm : a ≤ m) (ht : t ≤ b) : gate a b m t = 1 := by
  rw [gate,min_eq_left (show a/2 ≤ min (m-a/2) (2*b-t) from le_min (by linarith) (by linarith)),
    max_eq_right (by positivity),div_self (by positivity)]

lemma stable (ha : 0 < a) (he : 0 ≤ e) (hm : m' ≤ m+e) (ht : t ≤ t'+e) :
    gate a b m' t' ≤ gate a b m t + e/(a/2) := by
  rw [gate,gate,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right he)) ?_
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  rw [← min_add_add_right,← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right he) (min_le_min (by linarith) (by linarith))

end GateS50
#print axioms GateS50.stable
