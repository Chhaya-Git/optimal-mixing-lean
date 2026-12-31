module
public import Lift97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87 PlanE50
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → Option C} {G : Network V} {A : V → Finset (Option C)}
    {Z : Finset V} {m u : ℝ} {x y w : V} {k : ℕ} {o : C}

/-- A marked site supplies the mark field in the exposure plan.
Every mask off Z is unrestricted. -/
structure Transport (G : Network V) (A : V → Finset (Option C))
    (s : V → Option C) (Z : Finset V) (m : ℝ) (k : ℕ) (w : V) : Prop where
  ok : Admissible G none A s
  masks : ∀ x ∉ Z, A x = univ
  mark : w ∈ marked G none A Z m s
  cutoff : 2 ≤ m
  ceiling : k = ⌈m⌉₊
  room : k ≤ Fintype.card C

namespace Transport
variable (h : Transport G A s Z m k w)

def plan (o : C) := asPlan h.ok Z o w

include h in
theorem outside (hy : s y = none) : (h.plan o).names y = univ := by
  ext i
  rw [Plan.names_iff]
  simp only [mem_univ,iff_true]
  exact ⟨fun z hz => False.elim ((mem_inside.mp hz).1 hy),fun hi =>
    False.elim (notMem_empty y hi)⟩

theorem fixed :
    (h.plan o).frozen k y ↔ y ∈ marked G none A Z m s := by
  change (y ∈ Z ∨ y = w ∨ ((h.plan o).names y).card < k) ↔ _
  by_cases hz : y ∈ Z
  · exact iff_of_true (Or.inl hz) (mem_union_left _ hz)
  by_cases hw : y = w
  · exact iff_of_true (Or.inr (Or.inl hw)) (hw.symm ▸ h.mark)
  simp only [hz,hw,false_or,marked,mem_union,mem_filter,mem_active]
  by_cases hy : s y = none
  · simp only [hy,ne_eq,not_true_eq_false,false_and,h.outside hy,card_univ,
      not_lt.mpr h.room]
  · rw [plan,plan_card h.ok hy (h.masks y hz),h.ceiling,Nat.lt_ceil]
    exact (and_iff_right hy).symm

theorem frozen :
    OuterR50.frozen (h.plan o) k = marked G none A Z m s := by
  ext y
  simp only [OuterR50.frozen,mem_filter,mem_univ,true_and,h.fixed]

include h in
theorem chosen_iff (hi : Independent44.Indep G (G.nb x)) (hy : y ∈ G.nb x)
    (hb : s y ≠ none) :
    y ∈ chosen G none A Z m x s ↔ y ∉ marked G none A Z m s := by
  refine ⟨?_,chosen_of hi h.cutoff hy hb⟩
  intro he
  obtain ⟨_,hz,_,hl⟩ := mem_filter.mp (mem_inter.mp he).1
  intro hm
  rcases mem_union.mp hm with hm|hm
  · exact hz hm
  · exact hl.not_gt (mem_filter.mp hm).2

end Transport
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Transport.frozen
#print axioms PaperB.Redraw93.Transport.chosen_iff
