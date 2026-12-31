module
public import Product97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87 PlanE50
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → Option C} {G : Network V} {A : V → Finset (Option C)}
    {Z : Finset V} {m u : ℝ} {x y w : V} {k : ℕ} {o : C}

namespace Transport
variable (h : Transport G A s Z m k w)

/-- The score used in the independent-edge exposure argument is the
actual predicted list length at every eligible centre on no triangle.
In particular the current colour contributes exactly one. -/
theorem score_eq (hx : s x ≠ none) (hz : x ∉ Z)
    (hi : Independent44.Indep G (G.nb x)) :
    (h.plan o).score k x = meanSize G none A Z m x s := by
  let L := possible G none A Z m x s
  let U := insert (s x) L
  let q := draws G none A Z m x s
  let T := univ.filter fun i : C => some i ∈ U
  let f := fun i : Option C => if i = s x then (1:ℝ) else Coupon.miss q i
  have hL (i : Option C) (hh : i ∈ L) : i ≠ s x ∧ i ≠ none := by
    have he := (mem_candidates.mp hh).1
    simpa only [required,mem_erase,mem_univ,and_true] using he
  have hn : s x ∉ L := fun hh => (hL _ hh).1 rfl
  have ht : (h.plan o).score k x = ∑ i ∈ T, h.term o x i := by
    change (∑ i, h.term o x i) = _
    symm
    apply sum_subset (subset_univ _)
    intro i _ hn'
    have ho : some i ∉ U := fun he => hn' (mem_filter.mpr ⟨mem_univ _,he⟩)
    obtain ⟨hc,hout⟩ := not_or.mp (mt mem_insert.mpr ho)
    exact h.term_zero hx hi hc hout
  have he : (∑ i ∈ T, h.term o x i) = ∑ i ∈ U, f i := by
    apply sum_bij (fun i _ => some i)
    · exact fun i hi => (mem_filter.mp hi).2
    · exact fun _ _ _ _ h => Option.some.inj h
    · intro b hb
      cases b with
      | none =>
        rcases mem_insert.mp hb with he | hh
        · exact False.elim (hx he.symm)
        · exact False.elim ((hL _ hh).2 rfl)
      | some i => exact ⟨i,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
    · intro i hh
      rcases mem_insert.mp (mem_filter.mp hh).2 with hc | hc
      · exact (h.term_one hx hi hc.symm).trans (ite_eq_left hc).symm
      · exact (h.term_known hx hi hc).trans (ite_eq_right (hL _ hc).1).symm
  rw [ht,he,grid_mean (h.masks _ hz)]
  unfold U
  rw [sum_insert hn]
  apply congrArg₂ (· + ·)
  · exact ite_eq_left rfl
  · exact sum_congr rfl fun i hh => ite_eq_right (hL _ hh).1

end Transport
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Transport.score_eq
