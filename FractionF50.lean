module
public import BudgetF50

@[expose] public section

/-! An initial positive fraction uniformly over all proper colourings of the full graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace FractionF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}
open RangeF50 EnsembleY50

theorem probability (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V =>
      ¬BoundsE50.Poor G C (99/100) (threshold ℓ)) ≤ exp (-(Fintype.card V*ℓ/50)) :=
  (PoorL50.probability H.data hm H.colors (by norm_num) (RateF50.rate_nonneg H) (99/100)).trans
    (exp_le_exp.mpr (BudgetF50.cost H))

theorem full (hl : 10^36 ≤ ℓ) (hd : exp ℓ = (d:ℝ))
    (hn : (d:ℝ)^6 ≤ Fintype.card V) (hm : Even (Fintype.card V*d))
    (h₀ : 0 < Fintype.card C) (hq : Fintype.card C ≤ 2*d)
    (ha : (d:ℝ)/Fintype.card C ≤ ℓ-2*log ℓ+log 2-1/10) :
    uniform d (fun G : Network V =>
      ∃ σ : G.State C, 99/100*(Fintype.card V:ℝ) <
        Rare44.mass (fun v => (G.legal v σ).card ≤ ⌊ℓ/1000⌋₊)) ≤
      exp (-(Fintype.card V*ℓ/50)) := by
  have ht : 1 ≤ (d:ℝ) := by linarith [add_one_le_exp ℓ]
  have hs : (d:ℝ)^2 ≤ Fintype.card V :=
    (pow_le_pow_right₀ ht (by decide : 2 ≤ 6)).trans hn
  have H : Range (Fintype.card V) d (Fintype.card C) ℓ := ⟨⟨hl,hd,hs⟩,hn,h₀,hq,ha⟩
  refine le_trans (LawM50.mono d ?_) (probability H hm)
  rintro G _ ⟨σ,hσ⟩ h
  exact hσ.not_ge (h σ)

end FractionF50
#print axioms FractionF50.probability
#print axioms FractionF50.full
