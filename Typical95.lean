module
public import Many95
public import Shrink95
public import Checks94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

open Real

/-- Uniform measure on a fixed legal component passes all three
tests simultaneously except on this explicit fraction of the component. -/
theorem typical [Nonempty V] (hs : Admissible G blank A s)
    {d q : ℕ} (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d) (hl : 2 ≤ log (d:ℝ))
    (hu : ObserveU50.Classes G (log d)) (hq : 1 ≤ (q:ℝ)) (hqd : (q:ℝ)*log d ≤ 2*d)
    (hp : (Fintype.card C:ℝ) ≤ 2*d) (b : ℝ) :
    ∃ E : Finset (Class G blank A s),
      (E.card:ℝ) ≤ 6404*(d:ℝ)^5*(log d)^2/Fintype.card V * Fintype.card (Class G blank A s) ∧
      ∀ w ∉ E, let D := actual G blank A w.val
               let fmin := 1/((q:ℝ)*(log d)^2)
               let S := active w.val blank
               columns D (log d) ∧ D.localTest G hl S (canChange G blank A) fmin ∧
                 D.localTest G hl S (short G blank A b) fmin := by
  have hpos : 0 < (q:ℝ) := by linarith
  have hℓ : 0 < log (d:ℝ) := by linarith
  have hf : 0 < 1/((q:ℝ)*(log d)^2) := by positivity
  let S := active s blank
  obtain ⟨E,he,hte⟩ := (stationary hl hs S).tests hr b hf
  obtain ⟨F,hf',htf⟩ := column_family hs hr hd hu
  refine ⟨E∪F,?_,?_⟩
  · have bound := union_finite (by exact_mod_cast hd.le : (1:ℝ) ≤ d)
      (by linarith : 1 ≤ log (d:ℝ)) (Nat.cast_pos.mpr (Fintype.card_pos (α:=V)))
      hq hqd (Nat.cast_nonneg S.card) (Nat.cast_le.mpr (card_le_univ S)) (Nat.cast_nonneg _) hp
    apply (Nat.cast_le.mpr (card_union_le E F)).trans
    rw [Nat.cast_add]
    apply (add_le_add he hf').trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
    unfold S
    exact le_of_eq (by ring)
  · intro w hw
    obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hw)
    refine ⟨htf w h2,?_⟩
    rw [w.property.active_eq]
    exact hte w h1

end PaperB.Redraw93
#print axioms PaperB.Redraw93.typical
