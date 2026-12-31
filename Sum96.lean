module
public import Ladder96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

variable {d ℓ B H H' v : ℝ}

namespace Ladder96
variable (P : Ladder96 ℓ B)


theorem marked_mono (hu : u ≤ m) :
    marked G blank A Z u s ⊆ marked G blank A Z m s := by
  apply union_subset_union (Subset.refl _)
  exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 hu⟩

theorem floor_level (hl : 10^36 ≤ ℓ) : 2 ≤ 80*log ℓ := by
  have h : 2 ≤ ℓ := by linarith
  have ht := log_le_log (by norm_num : (0:ℝ) < 2) h
  have ha := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at ha
  linarith only [ht,ha]

theorem grid_budget (h : Frame96 G A Z d ℓ B)
    (ht : ∀ j ≤ P.N, ((marked G blank A Z (P.level j) s).card:ℝ) ≤
      2*P.a j*Fintype.card V) :
    ((marked G blank A Z 2 s).card:ℝ) ≤ Fintype.card V/(2*ℓ^2) ∧
      (∑ y, invSize G blank A s y) ≤ P.H*Fintype.card V/(2*ℓ) := by
  have hn : (0:ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have bound (j : ℕ) (hj : j ≤ P.N) {r : ℝ} (hr : P.a j ≤ 1/r) :
      ((marked G blank A Z (P.level j) s).card:ℝ) ≤ 2*Fintype.card V/r := by
    refine (ht j hj).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
      hn).trans_eq (by ring)
  have hN := bound P.N le_rfl P.endfrac
  constructor
  · have he : 2 ≤ P.level P.N := (floor_level h.large).trans (P.cutoff P.N le_rfl)
    have hd := h.dpos
    have hℓ := h.lpos
    exact (Nat.cast_le.mpr (card_le_card (marked_mono he))).trans (hN.trans
      ((le_add_of_nonneg_right (by positivity)).trans (tolerance96_grid h.large h.degree hn)))
  · refine (convert96 G blank A Z s P.pos P.N (fun j hj => bound j hj.le (P.decay j hj)) hN).trans ?_
    convert mul_le_mul_of_nonneg_right P.cost hn using 1 <;> ring

end Ladder96
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Ladder96.grid_budget
