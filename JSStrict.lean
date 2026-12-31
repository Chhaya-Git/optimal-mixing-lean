module
public import JSStrictSmall
public import JSStrictLarge
public import JSSharp

@[expose] public section

/-! Strict profile inequality in the residual near-colourability range.
For q times the proper-colouring exponent above 32, the already formalised
frozen-colouring moment argument works without a lower bound on the
total number of proper colourings. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

variable {d q : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

theorem strictCriterion157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hu : 32 < (q:ℝ)*allRate148 d q) : ProfileCriterion d q := by
  have H := coreWide hl h.1
  have hr := (positive157 hl h hu).le
  refine ⟨H,?_⟩
  intro x P D hn
  rcases (dev_nn x).eq_or_lt with hz|hz
  · by_contra! hc
    exact hn (D.flat_unique_wide H hr hz.symm
      (H.covers113 D (flat_aligned D.bal hz.symm)) hc).2
  rcases le_total (dev x) (((q:ℝ)-1)/2) with hb|hb
  · obtain ⟨σ,P',D',ha,hp⟩ := D.align
    rw [←hp]
    apply D'.strict_small157 hl h (mass157 hl h) hr ha (D'.sharp_entropy hl h)
    · rwa [dev_permute]
    rwa [dev_permute]
  exact D.strict_large157 hl h hu (D.sharp_entropy hl h) hb

theorem deepMany157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hu : 32 < (q:ℝ)*allRate148 d q) {γ : ℝ} (hγ : 0 < γ) :
    likely137 d (fun n G => exp ((n:ℝ)*(Draw84.rate d q - γ)) < Y115 q G) :=
  manyFromProfile (strictCriterion157 hl h hu) hγ

theorem deepFrozen157 (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q)
    (hu : 32 < (q:ℝ)*allRate148 d q) :
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) :=
  frozenFromProfile (strictCriterion157 hl h hu)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.strictCriterion157
#print axioms PaperB.Overlap107.deepMany157
#print axioms PaperB.Overlap107.deepFrozen157
