module
public import Active50Replay

@[expose] public section

/-! A plan gives each selected vertex four candidate colours. Every old blocker in the current set is selected and the dependencies have a deletion order. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace PlanBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
omit [Fintype V] [Fintype C]

def fan (G : Network V) (σ : V → C) (x : V) (c : Finset C) :=
  (G.nb x).filter fun y => σ y ∈ c

lemma edge : y ∈ fan G σ x A ↔ y ∈ G.nb x ∧ σ y ∈ A := mem_filter

def usable (G : Network V) (σ : V → C) (L : V → Finset C) (x : V) (R : ℝ) (A : Finset C) :=
  A ⊆ L x ∧ 4 ≤ A.card ∧ ((fan G σ x A).card:ℝ) ≤ R

def step (G : Network V) (σ : V → C) (L : V → Finset C) (W U : Finset V) (R : ℝ) :=
  U ⊆ W ∧ ∀ x ∈ W \ U, ∃ A, usable G σ L x R A ∧
    ∀ y ∈ fan G σ x A, y ∉ W

structure Plan (G : Network V) (σ : V → C) (L : V → Finset C)
    (W X Y : Finset V) (c : V → Finset C) (R : ℝ) : Prop where
  seed : X ∩ W ⊆ Y
  sub : Y ⊆ W
  good : ∀ x ∈ Y, usable G σ L x R (c x)
  closed : ∀ x ∈ Y, ∀ y ∈ fan G σ x (c x), y ∈ W → y ∈ Y
  first : ∀ T ⊆ Y, T.Nonempty → ∃ x ∈ T, ∀ y ∈ fan G σ x (c x), y ∉ T

def admits (G : Network V) (σ : V → C) (L : V → Finset C)
    (W X : Finset V) (R M : ℝ) :=
  ∃ Y c, Plan G σ L W X Y c R ∧ (Y.card:ℝ)+X.card ≤ M

def prefixSet (G : Network V) (σ : V → C) (W U X Y : Finset V) (c : V → Finset C) :=
  (W \ U) ∩ (X ∪ Y.biUnion (fun y => fan G σ y (c y)))

lemma split (h : step G σ L W U R) :
    ∃ f : V → Finset C, ∀ x ∈ W \ U, usable G σ L x R (f x) ∧
      ∀ y ∈ fan G σ x (f x), y ∉ W := by
  have hh : ∀ x, ∃ A, x ∈ W \ U → usable G σ L x R A ∧
      ∀ y ∈ fan G σ x A, y ∉ W := by
    intro x
    by_cases hx : x ∈ W \ U
    · obtain ⟨A,hA⟩ := h.2 x hx
      exact ⟨A,fun _ => hA⟩
    exact ⟨∅,fun hu => False.elim (hx hu)⟩
  exact Classical.axiomOfChoice hh

end PlanBA50
#print axioms PlanBA50.split
