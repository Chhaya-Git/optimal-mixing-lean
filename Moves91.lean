module
public import Family90

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset

variable {V α : Type*} [DecidableEq α]

/-- A nonblank site outside Z has a move if an alternative active colour
is absent from its neighbourhood. Sites in Z may obey extra restrictions. -/
def movable [Fintype α] (G : Network V) (c : V → α) (blank : α)
    (Z : Finset V) (x : V) : Prop :=
  c x ≠ blank ∧ x ∉ Z ∧ ∃ i ∈ required c blank x, ∀ y ∈ G.nb x, c y ≠ i

variable [Fintype V]

/-- Active sites outside both the move set and the exceptional set. -/
def blockedSites (c : V → α) (blank : α) (F Z : Finset V) : Finset V :=
  (exterior c blank)ᶜ \ (F ∪ Z)

theorem mem_blockedSites {c : V → α} {blank : α} {F Z : Finset V} {x : V} :
    x ∈ blockedSites c blank F Z ↔ c x ≠ blank ∧ x ∉ F ∧ x ∉ Z := by
  simp [blockedSites, exterior, not_or]

/-- No disjointness assumptions on the excluded sets are needed. -/
theorem blocked_size (c : V → α) (blank : α) (F Z : Finset V) :
    (Fintype.card V : ℝ) ≤ (exterior c blank).card + (F.card : ℝ) + Z.card +
      (blockedSites c blank F Z).card := by
  let B := exterior c blank
  let A := blockedSites c blank F Z
  have hc : univ ⊆ B ∪ F ∪ Z ∪ A := by
    intro x _
    simp only [A, blockedSites, ← show B = exterior c blank from rfl,
      mem_union, mem_sdiff, mem_compl]
    tauto
  have h := card_le_card hc
  rw [card_univ] at h
  exact_mod_cast h.trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))

variable [Fintype α]

/-- Absence of a required colour at a tested site would give a move. -/
theorem blocked_coverage (G : Network V) (c : V → α) (blank : α) (F Z : Finset V)
    (hf : ∀ x ∉ Z, x ∈ F ↔ movable G c blank Z x) :
    ∀ x ∈ blockedSites c blank F Z, ∀ i ∈ required c blank x,
      0 < neighbourCount G c x i := by
  intro x hx i hi
  obtain ⟨hc,hn,hz⟩ := mem_blockedSites.mp hx
  by_contra h
  apply hn
  refine (hf x hz).mpr ⟨hc,hz,i,hi,?_⟩
  intro y hy he
  exact h (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,he⟩⟩)

/-- Turn a small truncated release sum on the blocked sites into the
fixed-data event. The budget z only pays for the exceptional set. -/
theorem truncated_of_moves (d : ℕ) (G : Network V) (c : V → α) (blank : α)
    (F Z : Finset V) {z W ℓ : ℝ}
    (spec : Centred45.residual G d)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    (hf : ∀ x ∉ Z, x ∈ F ↔ movable G c blank Z x)
    (hz : (Z.card : ℝ) ≤ z)
    (ht : (∑ x ∈ blockedSites c blank F Z,
      min (released G c F (required c blank) x : ℝ) ℓ) ≤ W * ℓ) :
    truncatedEvent d c blank F
      ((Fintype.card V : ℝ) - (exterior c blank).card - F.card - z) W ℓ G := by
  refine ⟨spec,proper,blockedSites c blank F Z,fun _ hx => (mem_blockedSites.mp hx).1,
    ?_,blocked_coverage G c blank F Z hf,ht⟩
  linarith only [blocked_size c blank F Z, hz]

/-- To use only coverage, charge both excluded sets to z and use no
flexible flags. The release score then vanishes on every site. -/
theorem truncated_of_few_moves (d : ℕ) (G : Network V) (c : V → α) (blank : α)
    (F Z : Finset V) {z ℓ : ℝ}
    (spec : Centred45.residual G d)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    (hf : ∀ x ∉ Z, x ∈ F ↔ movable G c blank Z x)
    (hz : (Z.card : ℝ) + F.card ≤ z) (hl : 0 ≤ ℓ) :
    truncatedEvent d c blank ∅
      ((Fintype.card V : ℝ) - (exterior c blank).card - z) 0 ℓ G := by
  refine ⟨spec,proper,blockedSites c blank F Z,fun _ hx => (mem_blockedSites.mp hx).1,
    ?_,blocked_coverage G c blank F Z hf,?_⟩
  · linarith only [blocked_size c blank F Z, hz]
  · simp [released_zero, min_eq_left hl]

end PaperB.Penalty87

#print axioms PaperB.Penalty87.mem_blockedSites
#print axioms PaperB.Penalty87.blocked_size
#print axioms PaperB.Penalty87.blocked_coverage
#print axioms PaperB.Penalty87.truncated_of_moves
#print axioms PaperB.Penalty87.truncated_of_few_moves
