module
public import Large93

@[expose] public section

open scoped Classical
namespace PaperB.Redraw93
open Finset

/-- Pay one for every exceptional site and at most δ elsewhere.
The two exceptional sets may overlap. -/
theorem charge_short {V : Type*} [Fintype V] (S Z E : Finset V) (p : V → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (he : (E.card : ℝ) ≤ (Fintype.card V : ℝ)/5000)
    (hp : ∀ x ∈ S, p x ≤ 1) (h : ∀ x ∈ S, x ∉ Z → x ∉ E → p x ≤ δ) :
    (∑ x ∈ S, p x) ≤ (Fintype.card V : ℝ)/5000 + Z.card + Fintype.card V*δ := by
  have hu : (∑ x ∈ S, p x) ≤ ∑ x ∈ S, ((if x ∈ E ∪ Z then 1 else 0) + δ) := by
    apply sum_le_sum
    intro x hx
    split
    · exact (hp x hx).trans (le_add_of_nonneg_right hd)
    · rename_i hn
      obtain ⟨hne, hnz⟩ := not_or.mp (mt mem_union.mpr hn)
      rw [zero_add]
      exact h x hx hnz hne
  apply hu.trans
  rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) hd)
  have hc : (S.filter fun x => x ∈ E ∪ Z).card ≤ E.card + Z.card :=
    (card_le_card (show (S.filter fun x => x ∈ E ∪ Z) ⊆ E ∪ Z from
      fun _ hx => (mem_filter.mp hx).2)).trans (card_union_le E Z)
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add]
  exact add_le_add he le_rfl

theorem local_short {n m r z f δ : ℝ} (hn : 0 ≤ n) (hz : z ≤ n/10000)
    (hd : δ ≤ 1/10000) (hf : f ≤ 1/1000) (hp : r ≤ n/5000+z+n*δ)
    (hl : |m-r| ≤ n*f/10) : m ≤ 2*n/1000 := by
  linarith only [hn, hz, hp, (abs_le.mp hl).2, mul_le_mul_of_nonneg_left hd hn,
    mul_le_mul_of_nonneg_left hf hn]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.charge_short
#print axioms PaperB.Redraw93.local_short
