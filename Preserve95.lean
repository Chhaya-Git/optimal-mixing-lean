module
public import Experiment95
public import Component95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

theorem Rule.frozen (h : Q.mass J s t ≠ 0) (y : V) (hy : y ∉ J) :
    t y = s y :=
  ((Q.endpoint J h).1 y (fun he => hy (mem_inter.mp he).1)).symm

theorem Rule.change (hs : Admissible G blank A s) (h : Q.mass J s t ≠ 0) (y : V)
    (hy : t y ≠ s y) :
    y ∈ J ∧ s y ≠ blank ∧ t y ∈ A y ∧ t y ≠ blank ∧ ∀ z ∈ G.nb y, s z ≠ t y := by
  have he : y ∈ sites G blank A J s := by
    by_contra hx
    exact hy ((Q.endpoint J h).1 y hx).symm
  have hn := flex_inside G blank A s y (mem_inter.mp he).2
  exact ⟨(mem_inter.mp he).1,hn,(hs.list hn _).mp ((Q.endpoint J h).2 y he)⟩

theorem Rule.exterior_eq (hs : Admissible G blank A s) (h : Q.mass J s t ≠ 0) :
    ∀ y, t y = blank ↔ s y = blank := by
  intro y
  by_cases he : t y = s y
  · rw [he]
  · obtain ⟨_,hn,_,ht,_⟩ := Rule.change hs h y he
    simp [hn,ht]

theorem Rule.valid (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.mass J s t ≠ 0) : Admissible G blank A t := by
  constructor
  · intro y hy z hz
    by_cases he : t y = s y
    · rw [he] at hy ⊢
      by_cases he' : t z = s z
      · rw [he']
        exact hs.proper y hy z hz
      · exact Ne.symm ((Rule.change hs h z he').2.2.2.2 y ((G.sym _ _).mp hz))
    · obtain ⟨hy,_,_,_,hc⟩ := Rule.change hs h y he
      rw [Rule.frozen h z (hi y hy z hz)]
      exact hc z hz
  · intro y hy
    by_cases he : t y = s y
    · rw [he] at hy ⊢
      exact hs.allowed y hy
    · exact (Rule.change hs h y he).2.2.1

theorem Rule.connected (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.mass J s t ≠ 0) : Reach G blank A s t :=
  parallel_reach hs (Rule.valid hi hs h) (Rule.exterior_eq hs h) J hi (Rule.frozen h)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Rule.connected
#print axioms PaperB.Redraw93.Rule.valid
