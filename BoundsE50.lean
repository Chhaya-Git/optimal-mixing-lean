module
public import ProductE50

@[expose] public section

/-! A common set of hypotheses on the original graph.
The one-colour slack in the first test covers the extra ban.
The five-colour slack in the other tests covers the reduction
to independent neighbours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Root44 Marked44
namespace BoundsE50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {x v y : V} {a i : C} {m k k₀ N : ℕ} {ℓ b p : ℝ}

open PlanE50 RealizeE50

def rare (d : Plan G C) (m : ℕ) (z : ℝ) (v : V) :=
  d.brief m v ∧ d.score m v < z+5

def Poor (G : Network V) (C : Type*) [Fintype C] (p : ℝ) (m : ℕ) :=
  ∀ σ : G.State C, mass (fun v => (G.legal v σ).card ≤ m) ≤ p * Fintype.card V

structure Bounds (G : Network V) (C : Type*) [Fintype C] (p ℓ b : ℝ)
    (M k₀ k N : ℕ) : Prop where
  margin : p < 1
  order : k ≤ k₀
  lower : 320 * log ℓ ≤ 2*(k:ℝ)
  palette : k₀ ≤ Fintype.card C
  poor : Poor G C p k₀
  fixed : ∀ d : Plan G C, d.pins.card ≤ M → d.extra ⊆ G.nb d.mark →
    mass (d.brief k₀) ≤ p * Fintype.card V →
    mass (rare d k₀ (2*k)) ≤ (Fintype.card V:ℝ)/500
  grid : ∀ d : Plan G C, d.pins.card ≤ M → d.extra ⊆ G.nb d.mark →
    mass (d.brief k) ≤ (Fintype.card V:ℝ)/200 → ∀ j ≤ N,
    mass (rare d k (2/ScalesD50.price (b/ℓ) j)) ≤
      (Fintype.card V:ℝ)/(ScalesD50.r j)^10

variable {M : ℕ} {K : ℝ} {d : Plan G C} {s : space d L} (h : Matches d s)
include h

lemma count (hm : m ≤ Fintype.card C) :
    mass (GridD50.short m s) = mass (d.brief m) :=
  Fibre44.mass_congr (RealizeE50.brief h hm)

lemma short (hm : m ≤ Fintype.card C) (g : Poor G C p m) :
    InitialD50.scarce m p s := by
  rw [InitialD50.scarce,count h hm]
  refine le_trans ?_ (g d.state)
  apply mass_mono
  exact fun v hv => (d.count v).trans hv.2

lemma test (hm : m ≤ Fintype.card C) (H : Frame45.Frame (cut d) L ℓ K) (z : ℝ) :
    mass (fun v => GridD50.short m s v ∧ DeviationD50.forecast m d.mark v s < z) ≤
      mass (rare d m z) := by
  apply mass_mono
  intro v hv
  have he := (RealizeE50.brief h hm v).mp hv.1
  exact ⟨he,lt_of_le_of_lt (ProductE50.score h H _ he.1) (add_lt_add_left hv.2 _)⟩

end BoundsE50
#print axioms BoundsE50.short
#print axioms BoundsE50.test
