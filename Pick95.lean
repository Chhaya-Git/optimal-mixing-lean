module
public import Station95
public import Uniform95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

variable {Z : Finset V} {m : ℝ}

/-- Choose neighbours of long list length before the update. The centre
does not need to be in any particular length class. -/
def pick (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V) (m : ℝ)
    (J : Finset V) (s : V → C) :=
  J.filter fun y => y ∉ Z ∧ s y ≠ blank ∧ m ≤ (size G blank A s y:ℝ)

omit [Fintype V] in
theorem pick_indep (hi : Indep G J) : Indep G (pick G blank A Z m J s) :=
  fun y hy z hz he => hi y (mem_filter.mp hy).1 z hz (mem_filter.mp he).1

def Rule.adapt (Q : Rule G blank A) (Z : Finset V) (m : ℝ)
    (J : Finset V) (s t : V → C) := Q.mass (pick G blank A Z m J s) s t

/-- Every candidate site has a fixed list during any supported change on
the independent set, whether or not it was actually chosen. -/
theorem Rule.pick_eq (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.adapt Z m J s t ≠ 0) :
    pick G blank A Z m J s = pick G blank A Z m J t := by
  unfold Rule.adapt at h
  ext y
  simp only [pick,mem_filter]
  refine and_congr_right fun hy => and_congr_right fun _ => ?_
  rw [show t y ≠ blank ↔ s y ≠ blank from not_congr (Rule.exterior_eq hs h y)]
  refine and_congr_right fun hn => ?_
  have he := hs.same_list (Rule.valid (pick_indep hi) hs h) hn
    (mt (Rule.exterior_eq hs h y).mp hn)
    (fun z hz => (Rule.frozen h z (fun he => hi y hy z hz (mem_filter.mp he).1)).symm)
  rw [← actual_size,← actual_size,he]

theorem Rule.adapt_reverse (hi : Indep G J) (hs : Admissible G blank A s)
    (h : Q.adapt Z m J s t ≠ 0) :
    Q.adapt Z m J s t = Q.adapt Z m J t s := by
  unfold Rule.adapt
  rw [← Rule.pick_eq hi hs h]
  exact Rule.reverse (pick_indep hi) hs h

theorem Rule.adapt_balance (Q : Rule G blank A) (hi : Indep G J)
    (hs : Admissible G blank A s) (ht : Admissible G blank A t) :
    Q.adapt Z m J s t = Q.adapt Z m J t s := by
  by_cases h : Q.adapt Z m J s t = 0
  · by_cases h' : Q.adapt Z m J t s = 0
    · exact h.trans h'.symm
    · exact (Rule.adapt_reverse hi ht h').symm
  · exact Rule.adapt_reverse hi hs h

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Rule.pick_eq
#print axioms PaperB.Redraw93.Rule.adapt_balance
