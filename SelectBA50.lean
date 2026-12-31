module
public import BudgetBA50

@[expose] public section

/-! Assemble the two early rounds, the degree rounds and the serial tail. Assign a proper colouring from the selected candidate lists. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace SelectBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50 EarlyBA50

variable (P : Problem G S σ B L d ℓ)
include P

theorem select (hx : (X.card:ℝ) ≤ Fintype.card V/(d:ℝ)^5) :
    admits G σ L S X d (Fintype.card V/(d:ℝ)^3) := by
  let T := remaining G σ B ℓ S
  let W := remaining G σ B ℓ T
  have h₁ := EarlyBA50.round P (Subset.refl S)
  have h₂ := EarlyBA50.round P h₁.1
  have hp := P.range.data.hℓ
  have hs : (W.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  have h := IterateBA50.iterate P X 10 (h₂.1.trans h₁.1) (EarlyBA50.second P)
    ((BudgetBA50.tail P.range.data hs).trans (BudgetBA50.size P.range.data))
  have ha := CostBA50.extend h₂ (BudgetBA50.large P.range.data) (by positivity) h
  have hb := CostBA50.extend h₁ le_rfl (by positivity) ha
  exact IterateBA50.raise hb (BudgetBA50.bound P.range.data hs hx)

theorem assignment [Nonempty C] (hx : (X.card:ℝ) ≤ Fintype.card V/(d:ℝ)^5) :
    ∃ Y c τ, Plan G σ L S X Y c d ∧ PartialZ50.proper G Y τ ∧
      ∀ x ∈ Y, τ x ∈ c x := by
  obtain ⟨Y,c,h,hc⟩ := select P hx
  have hs : (Y.card:ℝ) ≤ Fintype.card V/(d:ℝ)^3 := by linarith
  have ht : ∀ T ⊆ Y, T.Nonempty → ∃ x ∈ T, (G.nb x ∩ T).card < (c x).card := by
    intro T hT hn
    obtain ⟨x,hx,he⟩ := SerialBA50.vertex P.thin ((Nat.cast_le.mpr (card_le_card hT)).trans hs) hn
    exact ⟨x,hx,he.trans_le (h.good x (hT hx)).2.1⟩
  obtain ⟨τ,hτ,hv⟩ := greedy ht
  exact ⟨Y,c,τ,h,hτ,hv⟩

end SelectBA50
#print axioms SelectBA50.assignment
