module
public import Term97
public import Avoid93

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

theorem term_miss (hx : s x ≠ none) (hi : Independent44.Indep G (G.nb x)) {i : C}
    (ha : ∀ y ∈ G.nb x, y ∉ chosen G none A Z m x s → s y ≠ some i) :
    h.term o x i = Coupon.miss (draws G none A Z m x s) (some i) := by
  have hsub : chosen G none A Z m x s ⊆ (inside G s).nb x := by
    intro y hy
    exact mem_inside.mpr ⟨hx,flex_inside _ _ _ _ y (mem_inter.mp hy).2,chosen_sub hy⟩
  unfold term draws
  rw [miss_prod]
  refine Eq.trans (prod_subset hsub ?_).symm ?_
  · intro y hy ho
    obtain ⟨_,hb,hg⟩ := mem_inside.mp hy
    rw [h.fixed_neighbour hi hg hb ho,ind_pos (ha y hg ho)]
  · exact prod_congr rfl fun y hy => h.selected hy i

theorem term_one (hx : s x ≠ none) (hi : Independent44.Indep G (G.nb x)) {i : C}
    (he : s x = some i) : h.term o x i = 1 := by
  have ho (y : V) (hy : y ∈ G.nb x) (_ : y ∉ chosen G none A Z m x s) :
      s y ≠ some i := by rw [← he]; exact h.ok.proper x hx y hy
  rw [h.term_miss hx hi ho,draws,miss_prod]
  apply prod_eq_one
  intro y hy
  have hb := flex_inside _ _ _ _ y (mem_inter.mp hy).2
  have hn : some i ∉ (actual G none A s).legal y :=
    fun hn => ((h.ok.list hb _).mp hn).2.2 x ((G.sym x y).mp (chosen_sub hy)) he
  rw [full_prob,ite_eq_right hn,sub_zero]

theorem term_known (hx : s x ≠ none) (hi : Independent44.Indep G (G.nb x)) {i : C}
    (hc : some i ∈ possible G none A Z m x s) :
    h.term o x i = Coupon.miss (draws G none A Z m x s) (some i) :=
  h.term_miss hx hi (mem_candidates.mp hc).2

end Transport
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Transport.term_miss
#print axioms PaperB.Redraw93.Transport.term_one
#print axioms PaperB.Redraw93.Transport.term_known
