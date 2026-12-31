module
public import Allowed95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}

/-- The site probabilities have support on the legal list. On a fixed
legal list a move and its reverse have equal probabilities. -/
structure Rule (G : Network V) (blank : C) (A : V → Finset C) where
  draw : (V → C) → V → Coupon.Draw C
  legal : ∀ s y i, (draw s y).p i ≠ 0 → i ∈ (actual G blank A s).legal y
  symmetric : ∀ s t y, y ∈ flexible G blank A s → y ∈ flexible G blank A t →
    (actual G blank A s).legal y = (actual G blank A t).legal y →
    (draw s y).p (t y) = (draw t y).p (s y)

def sites (G : Network V) (blank : C) (A : V → Finset C) (J : Finset V) (s : V → C) :=
  J ∩ flexible G blank A s

def Rule.mass (Q : Rule G blank A) (J : Finset V) (s t : V → C) :=
  average (Q.draw s) (fun u => ind (u = t)) (sites G blank A J s).toList s

theorem Rule.formula (Q : Rule G blank A) (J : Finset V) (s t : V → C) :
    Q.mass J s t =
      ind (∀ z ∉ sites G blank A J s, s z = t z) *
      ∏ y ∈ sites G blank A J s, (Q.draw s y).p (t y) := by
  rw [mass,atom _ _ _ _ (nodup_toList _),toList_toFinset]
  simp only [mem_toList]

theorem Rule.endpoint (Q : Rule G blank A) (J : Finset V) (h : Q.mass J s t ≠ 0) :
    (∀ z ∉ sites G blank A J s, s z = t z) ∧
    (∀ y ∈ sites G blank A J s, t y ∈ (actual G blank A s).legal y) := by
  rw [formula] at h
  constructor
  · by_contra he
    simp [ind,he] at h
  · intro y hy
    apply Q.legal
    intro he
    exact h (by rw [prod_eq_zero hy he,mul_zero])

/-- Lazy uniform redraws used in Sections 8 and 9. -/
def partialRule (G : Network V) (blank : C) (A : V → Finset C)
    {ℓ : ℝ} (hl : 2 ≤ ℓ) : Rule G blank A where
  draw s := (actual G blank A s).draw hl
  legal s := (actual G blank A s).support hl
  symmetric s t y hs ht he := by
    have h₁ := (actual G blank A t).current y
    have h₂ := (actual G blank A s).current y
    rw [he] at h₂
    simp only [Lists.draw,Lists.weight,hs,ht,he,h₁,h₂,↓reduceIte,true_and]
    simp only [eq_comm]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Rule.endpoint
#print axioms PaperB.Redraw93.partialRule
