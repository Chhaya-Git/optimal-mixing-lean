module
public import Hold96
public import Reciprocal96

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset
variable {V C : Type*} [Fintype C] [DecidableEq C]

/-- The reciprocal list length extended by zero outside the active set. -/
def invSize (G : Network V) (blank : C) (A : V → Finset C) (s : V → C) (x : V) : ℝ :=
  if s x ≠ blank then 1/(size G blank A s x:ℝ) else 0

theorem invSize_nonneg (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) : 0 ≤ invSize G blank A s x := by
  unfold invSize
  split
  · positivity
  · exact le_rfl

theorem invSize_le_one (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) (x : V) : invSize G blank A s x ≤ 1 := by
  unfold invSize
  split
  · have hs : 1 ≤ (size G blank A s x:ℝ) := by simp [size]
    exact (div_le_one (zero_lt_one.trans_le hs)).mpr hs
  · exact zero_le_one

variable [Fintype V]

/-- Every reciprocal above a grid threshold comes from a marked site.
Any additional marked sites only increase the count. -/
theorem invSize_marked (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (s : V → C) {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun x => t < invSize G blank A s x).card:ℝ) ≤
      (marked G blank A Z (1/t) s).card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  have h := (mem_filter.mp hx).2
  unfold invSize at h
  split at h
  · rename_i hactive
    have hs : (0:ℝ) < size G blank A s x := Nat.cast_pos.mpr (Nat.succ_pos _)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_active.mpr hactive,?_⟩
    exact (lt_div_iff₀ ht).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hs).mp h)
  · exact False.elim (not_lt_of_ge ht.le h)

theorem convert96 (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (s : V → C) {v b : ℝ} (hv : 0 < v) (N : ℕ)
    (h : ∀ j : ℕ, j < N →
      ((marked G blank A Z (1/(2^j*v)) s).card:ℝ) ≤ 2*Fintype.card V/(4:ℝ)^j)
    (hN : ((marked G blank A Z (1/(2^N*v)) s).card:ℝ) ≤ b) :
    (∑ x, invSize G blank A s x) ≤ 5*Fintype.card V*v+b := by
  apply reciprocal96 _ (invSize_nonneg G blank A s) (invSize_le_one G blank A s) hv N
  · exact fun j hj => (invSize_marked G blank A Z s (by positivity)).trans (h j hj)
  · exact (invSize_marked G blank A Z s (by positivity)).trans hN

end PaperB.Redraw93
#print axioms PaperB.Redraw93.invSize_nonneg
#print axioms PaperB.Redraw93.invSize_le_one
#print axioms PaperB.Redraw93.invSize_marked
#print axioms PaperB.Redraw93.convert96
