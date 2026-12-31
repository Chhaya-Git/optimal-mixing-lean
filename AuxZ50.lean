module
public import PartialZ50

@[expose] public section

/-! Complete a proper partial colouring in an enlarged palette without changing the tested lists. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace AuxZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open PartialZ50
variable {S : Finset V} {τ : V → I}

def tagged (I : Type*) (B : Finset C) : Finset (C ⊕ I) := B.image Sum.inl
def fill (S : Finset V) (σ : V → C) (τ : V → I) (x : V) : C ⊕ I :=
  if x ∈ S then Sum.inl (σ x) else Sum.inr (τ x)

omit [Fintype C] in
lemma card (I : Type*) (B : Finset C) : (tagged I B).card = B.card :=
  card_image_of_injective _ Sum.inl_injective

omit [Fintype V] [Fintype C] [Fintype I] in
lemma proper (h : PartialZ50.proper G S σ) (ht : G.proper τ) :
    G.proper (fill S σ τ) := by
  intro x y hy
  by_cases hx : x ∈ S <;> by_cases hz : y ∈ S <;>
    simp only [fill,hx,hz,↓reduceIte,ne_eq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      not_false_eq_true]
  · exact h x hx y hy hz
  exact ht x y hy

omit [Fintype C] [Fintype I] in
lemma active (h : ∀ x ∈ S, σ x ∈ B) (τ : V → I) :
    SourceQ50.inside (fill S σ τ) (tagged I B) = S := by
  ext v
  rw [SourceQ50.mem]
  by_cases hv : v ∈ S
  · simp [fill,tagged,hv,h v hv]
  simp [fill,tagged,hv]

omit [Fintype C] [Fintype I] in
theorem choices (G : Network V) (S : Finset V) (B : Finset C) (σ : V → C) (τ : V → I)
    (v : V) : WitnessQ50.choices G (tagged I B) (fill S σ τ) v =
    tagged I (legal G S σ B v) := by
  ext c
  rcases c with i|j
  · have he (y : V) : fill S σ τ y ≠ Sum.inl i ↔ y ∈ S → σ y ≠ i := by
      by_cases hy : y ∈ S <;> simp [fill,hy]
    simp [WitnessQ50.choices,tagged,he,PartialZ50.mem]
  simp [WitnessQ50.choices,tagged]

end AuxZ50
#print axioms AuxZ50.proper
#print axioms AuxZ50.choices
