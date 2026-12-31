module
public import SignedErrors101

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Real Independent44 Rare44 Redraw48 Penalty87 Tables92
set_option maxHeartbeats 550000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {U : Finset V}
    {σ : G.State C} {x : V} {a : ↥(Pins50.lists G U σ x)} {ℓ : ℝ}

/-- Explicitly transport the predictions across the decidable equality
used for the palette. The finite palette in the counting theorem has its
own computable equality. -/
theorem estimates [e : DecidableEq C] (hL : 10^36 ≤ ℓ) (hl : 2 ≤ ℓ)
    (hu : ObserveU50.Classes G ℓ) (s : Space G U σ x a)
    (ht : errors hl s < tolerance (Fintype.card V) (exp ℓ) ℓ) :
    let A := masks s
    let c := colour s
    let D := actual G none A c
    columns D ℓ ∧ D.localTest G hl (active c none) (short G none A (c₃ choiceB*ℓ)) (1/1000) ∧
      relative ((flexible G none A c).card:ℝ)
        (D.after G hl (active c none) (canChange G none A)) <
        tolerance (Fintype.card V) (exp ℓ) ℓ := by
  rw [show e = (fun a b => Classical.propDecidable (a=b)) from Subsingleton.elim _ _]
  have h₁ := sparse_nn hl (movement G) s
  have h₂ := sparse_nn hl (small G (c₃ choiceB * ℓ)) s
  have h₃ : 0 ≤ ∑ j, relative (users j s) (forecast j s) :=
    sum_nonneg fun j _ => column_nn j s
  unfold errors at ht
  refine ⟨good_cols hL hu s ?_, good_short hL hl (small G (c₃ choiceB * ℓ)) s ?_, ?_⟩
  · intro j
    have he := single_le_sum (f:=fun j => relative (users j s) (forecast j s))
      (fun j _ => column_nn j s) (mem_univ j)
    linarith only [he,ht,h₁,h₂]
  · linarith only [ht,h₁,h₃]
  exact lt_of_le_of_lt (le_add_of_nonneg_right (add_nonneg h₂ h₃))
    (by rw [← add_assoc]; exact ht)
end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.estimates
