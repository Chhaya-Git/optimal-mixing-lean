module
public import Freeze97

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

omit [Fintype V] in
theorem mem_candidates {R : Finset V} {i : Option C} :
    i ∈ candidates G s none R x ↔
      i ∈ required s none x ∧ ∀ y ∈ G.nb x, y ∉ R → s y ≠ i :=
  Finset.mem_filter

/-- For redrawn sites the plan uses the same uniform probabilities
as the independent redraw in the component argument. -/
theorem selected (hy : y ∈ chosen G none A Z m x s) (i : C) :
    (h.plan o).factor k i y =
      1-(((fullRule G none A).draw s y).p (some i)) := by
  obtain ⟨_,hz,hb,hl⟩ := mem_filter.mp (mem_inter.mp hy).1
  have ho : y ∉ marked G none A Z m s := by
    intro he
    exact hl.not_gt (mem_filter.mp ((mem_union.mp he).resolve_left hz)).2
  have hf := mt (h.fixed (o:=o)).mp ho
  rw [Plan.factor,ite_eq_right hf,full_prob,plan,plan_card h.ok hb (h.masks y hz)]
  simp only [plan_legal h.ok hb (h.masks y hz)]

theorem fixed_neighbour (hi : Independent44.Indep G (G.nb x)) (hy : y ∈ G.nb x)
    (hb : s y ≠ none) (ho : y ∉ chosen G none A Z m x s) (i : C) :
    (h.plan o).factor k i y = ind (s y ≠ some i) := by
  have hf := (h.fixed (o:=o)).mpr (not_not.mp (mt (h.chosen_iff hi hy hb).mpr ho))
  rw [Plan.factor,ite_eq_left hf]
  have he : (i ≠ (h.plan o).state.val y) ↔ s y ≠ some i := by
    apply not_congr
    change i = (s y).getD o ↔ _
    have hh := colour_get s o hb
    exact ⟨fun ha => hh.symm.trans (congrArg some ha.symm),
      fun ha => Option.some.inj (ha.symm.trans hh.symm)⟩
  rw [propext he]

/-- Product of all neighbour factors for a specified label. -/
def term (o : C) (x : V) (i : C) :=
  ∏ y ∈ (inside G s).nb x, (h.plan o).factor k i y

theorem term_zero (hx : s x ≠ none) (hi : Independent44.Indep G (G.nb x))
    {i : C} (hc : some i ≠ s x) (hn : some i ∉ possible G none A Z m x s) :
    h.term o x i = 0 := by
  have he : ¬∀ y ∈ G.nb x, y ∉ chosen G none A Z m x s → s y ≠ some i := by
    intro ha
    apply hn
    unfold possible
    exact mem_candidates.mpr ⟨by simp [required,hc],ha⟩
  push Not at he
  obtain ⟨y,hy,ho,hc'⟩ := he
  have hb : s y ≠ none := by rw [hc']; simp
  apply prod_eq_zero (mem_inside.mpr ⟨hx,hb,hy⟩)
  rw [h.fixed_neighbour hi hy hb ho,ind_neg (not_not.mpr hc')]

end Transport
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Transport.selected
#print axioms PaperB.Redraw93.Transport.fixed_neighbour
#print axioms PaperB.Redraw93.Transport.term_zero
