module
public import Pick95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

variable {Z : Finset V} {m : ℝ}

def Rule.expect (Q : Rule G blank A) (Z : Finset V) (m : ℝ)
    (J : Finset V) (s : V → C) (f : (V → C) → ℝ) :=
  average (Q.draw s) f (sites G blank A (pick G blank A Z m J s) s).toList s

theorem Rule.expand (Q : Rule G blank A) (Z : Finset V) (m : ℝ)
    (J : Finset V) (s : V → C) (f : (V → C) → ℝ) :
    Q.expect Z m J s f = ∑ u, Q.adapt Z m J s u * f u := avg_atoms _ _ _ _

/-- The chosen set may vary with the assignment. Its invariance along
legal transitions suffices for stationarity on each component. -/
theorem Rule.adapt_stationary (Q : Rule G blank A) (Z : Finset V) (m : ℝ)
    (hi : Indep G J) (hs : Admissible G blank A s) (f : (V → C) → ℝ) :
    (∑ w : Class G blank A s, Q.expect Z m J w.val f) =
      ∑ w : Class G blank A s, f w.val := by
  simp only [Rule.expand]
  refine invariant (Reach G blank A s) (Q.adapt Z m J) ?_ ?_ ?_ f
  · intro x _
    exact rowsum _ _ _
  · intro x hx y hxy
    unfold Rule.adapt at hxy
    exact hx.trans (Rule.connected (pick_indep hi) (hx.valid hs) hxy)
  · intro x hx y hy
    exact Q.adapt_balance hi (hx.valid hs) (hy.valid hs)

theorem full_same {y : V}
    (he : (actual G blank A s).legal y = (actual G blank A t).legal y) (i : C) :
    ((fullRule G blank A).draw s y).p i = ((fullRule G blank A).draw t y).p i := by
  let p := fun L : Finset C => if i ∈ L then 1/(L.card:ℝ) else 0
  exact congrArg p he

/-- Full uniform redraw has equal rows anywhere in its support.
This is the point where the partial redraw of Section 8 would fail. -/
theorem full_row (hi : Indep G J) (hs : Admissible G blank A s)
    (h : (fullRule G blank A).adapt Z m J s t ≠ 0) (u : V → C) :
    (fullRule G blank A).adapt Z m J s u = (fullRule G blank A).adapt Z m J t u := by
  have he := Rule.pick_eq hi hs h
  unfold Rule.adapt at h ⊢
  have hsit := Rule.sites_eq (pick_indep hi) hs h
  have hoff := (Rule.endpoint _ _ h).1
  rw [← he,Rule.formula,Rule.formula,← hsit]
  have hm : (∀ z ∉ sites G blank A (pick G blank A Z m J s) s, s z = u z) ↔
      (∀ z ∉ sites G blank A (pick G blank A Z m J s) s, t z = u z) := by
    exact forall_congr' fun z => forall_congr' fun hz => by rw [hoff z hz]
  rw [propext hm]
  congr 1
  apply prod_congr rfl
  intro y hy
  obtain ⟨hj,hf⟩ := mem_inter.mp hy
  exact full_same (Rule.same (pick_indep hi) hs h hj (flex_inside G blank A s y hf)) _

theorem full_expect (hi : Indep G J) (hs : Admissible G blank A s)
    (h : (fullRule G blank A).adapt Z m J s t ≠ 0) (f : (V → C) → ℝ) :
    (fullRule G blank A).expect Z m J s f = (fullRule G blank A).expect Z m J t f := by
  rw [Rule.expand,Rule.expand]
  exact sum_congr rfl fun u _ => congrArg (· * f u) (full_row hi hs h u)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Rule.adapt_stationary
#print axioms PaperB.Redraw93.full_expect
