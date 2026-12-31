module
public import Retain94

@[expose] public section

namespace PaperB.Redraw93
open Finset

/-- Second moment estimate on a finite space with counting measure. -/
theorem bad_states {Ω : Type*} [Fintype Ω] (r : Ω → ℝ) {b t : ℝ}
    (ht : 0 < t) (h : ∑ s, (r s)^2 ≤ b*Fintype.card Ω) :
    ((univ.filter fun s => t < |r s|).card:ℝ) ≤ b/t^2*Fintype.card Ω := by
  let B := univ.filter fun s => t < |r s|
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht)]
  calc
    (B.card:ℝ)*t^2 = ∑ _s ∈ B, t^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ B, (r s)^2 := by
      refine sum_le_sum fun s hs => ?_
      rw [← sq_abs (r s)]
      exact pow_le_pow_left₀ ht.le (mem_filter.mp hs).2.le _
    _ ≤ ∑ s, (r s)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := h

/-- The events may be dependent. A total second moment budget below one
guarantees a single state satisfying every requested bound. -/
theorem simultaneous {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
    (J : Finset I) (r : I → Ω → ℝ) (b t : I → ℝ)
    (ht : ∀ i ∈ J, 0 < t i)
    (h : ∀ i ∈ J, ∑ s, (r i s)^2 ≤ b i*Fintype.card Ω)
    (hb : ∑ i ∈ J, b i/(t i)^2 < 1) :
    ∃ s, ∀ i ∈ J, |r i s| ≤ t i := by
  classical
  let B (i : I) := univ.filter fun s => t i < |r i s|
  have hn : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hf
  have cover : (univ : Finset Ω) ⊆ J.biUnion B := by
    intro s _
    obtain ⟨i,hi,hbad⟩ := hf s
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ s,hbad⟩⟩
  have hu := (card_le_card cover).trans card_biUnion_le
  rw [card_univ] at hu
  apply lt_irrefl (Fintype.card Ω:ℝ)
  calc
    (Fintype.card Ω:ℝ) ≤ ∑ i ∈ J, ((B i).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hu
    _ ≤ ∑ i ∈ J, b i/(t i)^2*Fintype.card Ω :=
      sum_le_sum fun i hi => bad_states (r i) (ht i hi) (h i hi)
    _ < _ := by rw [← sum_mul]; exact mul_lt_of_lt_one_left hn hb

end PaperB.Redraw93
#print axioms PaperB.Redraw93.bad_states
#print axioms PaperB.Redraw93.simultaneous
