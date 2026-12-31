module
public import ColourBA50

@[expose] public section

/-! Nonemptiness of the colouring space on the spectral event outside a finite explicit exceptional probability. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace ProbabilityBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 EnsembleY50

def error (n d : ℕ) (ℓ : ℝ) := 2*(d:ℝ)^3/n + exp (-(n*ℓ/200))

theorem conditions (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬(Centred45.residual G d → Conditions G C d ℓ)) ≤
      error (Fintype.card V) d ℓ := by
  have ht : uniform d (fun G : Network V => ¬(Centred45.residual G d → Active G C ℓ)) ≤
      exp (-(Fintype.card V*ℓ/200)) := by
    refine (LawM50.mono d ?_).trans (ProbabilityZ50.probability H hm)
    exact fun _ _ hf => not_imp.mp hf
  exact LawM50.combine d (AppliedM50.two H.data) ht
    (fun _ hd hu ha hs => ⟨H,hd,hs,hu,ha hs⟩)

theorem nonempty (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬Nonempty (G.State C)) ≤
      error (Fintype.card V) d ℓ := by
  refine (LawM50.mono d ?_).trans (conditions H hm)
  exact fun _ _ h k => h.2 (ColourBA50.nonempty (k h.1))

end ProbabilityBA50
#print axioms ProbabilityBA50.conditions
#print axioms ProbabilityBA50.nonempty
