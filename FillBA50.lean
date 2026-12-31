module
public import SelectBA50

@[expose] public section

/-! Realise a batch assignment on a partial colouring. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace FillBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50
variable {τ : V → C}

def fill (Y : Finset V) (σ τ : V → C) (x : V) := if x ∈ Y then τ x else σ x

omit [Fintype V] [Fintype C] in
lemma proper (hσ : PartialZ50.proper G S σ) (P : Plan G σ L S X Y c R)
    (hτ : PartialZ50.proper G Y τ) (h : ∀ x ∈ Y, τ x ∈ c x) :
    PartialZ50.proper G S (fill Y σ τ) := by
  have he : ∀ x ∈ Y, ∀ y ∈ G.nb x, y ∈ S → y ∉ Y → σ y ≠ τ x := by
    intro x hx y hy hs hn hz
    exact hn (P.closed x hx y (edge.mpr ⟨hy,hz.symm ▸ h x hx⟩) hs)
  intro x hx y hy hw
  by_cases ha : x ∈ Y <;> by_cases hb : y ∈ Y <;>
    simp only [fill,ha,hb,↓reduceIte]
  · exact hτ x ha y hy hb
  · exact (he x ha y hy hw hb).symm
  · exact he y hb x ((G.sym _ _).mp hy) hx ha
  exact hσ x hx y hy hw

theorem batch [Nonempty C] (P : Problem G S σ B L d ℓ)
    (hx : (X.card:ℝ) ≤ Fintype.card V/(d:ℝ)^5) :
    ∃ τ, PartialZ50.proper G S τ ∧ (∀ x ∈ X ∩ S, τ x ∈ L x) ∧
      ∀ x ∈ S, τ x = σ x ∨ τ x ∈ L x := by
  obtain ⟨Y,c,τ,h,ht,hv⟩ := SelectBA50.assignment P hx
  have he : ∀ x ∈ Y, fill Y σ τ x ∈ L x := by
    intro x hx
    rw [fill,ite_eq_left hx]
    exact (h.good x hx).1 (hv x hx)
  refine ⟨_,proper P.proper h ht hv,fun x hx => he x (h.seed hx),?_⟩
  intro x _
  by_cases hx : x ∈ Y
  · exact Or.inr (he x hx)
  exact Or.inl (ite_eq_right hx)

end FillBA50
#print axioms FillBA50.batch
