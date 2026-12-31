module
public import Preserve95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

theorem Rule.same (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.mass J s t ≠ 0) {y : V} (hy : y ∈ J) (hn : s y ≠ blank) :
    (actual G blank A s).legal y = (actual G blank A t).legal y := by
  refine hs.same_list (Rule.valid hi hs h) hn (mt (Rule.exterior_eq hs h y).mp hn) ?_
  exact fun z hz => (Rule.frozen h z (hi y hy z hz)).symm

/-- Membership in the flexible set is unchanged inside J. -/
theorem Rule.sites_eq (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.mass J s t ≠ 0) :
    sites G blank A J s = sites G blank A J t := by
  ext y
  simp only [sites,mem_inter,flex_card]
  refine and_congr_right fun hy => ?_
  rw [show t y ≠ blank ↔ s y ≠ blank from not_congr (Rule.exterior_eq hs h y)]
  exact and_congr_right fun hn => by rw [Rule.same hi hs h hy hn]

theorem Rule.reverse (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.mass J s t ≠ 0) : Q.mass J s t = Q.mass J t s := by
  have he := Rule.sites_eq hi hs h
  have hoff := (Q.endpoint J h).1
  have hoff' : ∀ z ∉ sites G blank A J s, t z = s z := fun z hz => (hoff z hz).symm
  rw [formula,formula,← he,ind_pos hoff,ind_pos hoff']
  apply congrArg (fun r : ℝ => 1*r)
  apply prod_congr rfl
  intro y hy
  obtain ⟨hj,hf⟩ := mem_inter.mp hy
  have hf' : y ∈ flexible G blank A t := (mem_inter.mp (he ▸ hy :
    y ∈ sites G blank A J t)).2
  exact Q.symmetric s t y hf hf' (Rule.same hi hs h hj (flex_inside G blank A s y hf))

theorem Rule.balance (Q : Rule G blank A) (hi : Indep G J) (hs : Admissible G blank A s)
    (ht : Admissible G blank A t) : Q.mass J s t = Q.mass J t s := by
  by_cases h : Q.mass J s t = 0
  · by_cases h' : Q.mass J t s = 0
    · exact h.trans h'.symm
    · exact (Rule.reverse hi ht h').symm
  · exact Rule.reverse hi hs h

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Rule.balance
#print axioms PaperB.Redraw93.Rule.sites_eq
