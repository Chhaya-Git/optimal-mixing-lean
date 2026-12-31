module
public import DecayBA50

@[expose] public section

/-! Iterate the degree deletions and lift the serial plan back to the beginning of these rounds. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace IterateBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50 LateBA50 DecayBA50

omit [Fintype V] [Fintype C] in
lemma raise {a b : ℝ} (h : admits G σ L W X R a) (hab : a ≤ b) :
    admits G σ L W X R b := by
  obtain ⟨Y,c,h,hc⟩ := h
  exact ⟨Y,c,h,hc.trans hab⟩

variable (P : Problem G S σ B L d ℓ)
include P

theorem iterate (X : Finset V) (m : ℕ)
    (hs : W ⊆ S) (ht : (W.card:ℝ) ≤ tiny ℓ*Fintype.card V)
    (hu : (rate d ℓ)^m * W.card ≤ Fintype.card V/(d:ℝ)^3) :
    admits G σ L W X (400*ℓ)
      ((400*ℓ+2)^m * ((rate d ℓ)^m * W.card + X.card)) := by
  induction m generalizing W with
  | zero =>
    simp only [pow_zero,one_mul] at hu ⊢
    exact SerialBA50.serial P hs hu X
  | succ m ih =>
    let T := remain G (Fintype.card C) W
    have hp := P.range.data.hℓ
    have hr : 0 ≤ rate d ℓ := by unfold rate; positivity
    have he : (rate d ℓ)^m*T.card ≤ (rate d ℓ)^(m+1)*W.card := by
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (DecayBA50.bound P.toConditions ht) (pow_nonneg hr _)
    have hw : T ⊆ W := filter_subset _ _
    have h' := ih (hw.trans hs) ((Nat.cast_le.mpr (card_le_card hw)).trans ht) (he.trans hu)
    rw [pow_succ' (400*ℓ+2),mul_assoc]
    refine CostBA50.extend (LateBA50.round P hs) le_rfl (by positivity) (raise h' ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left he _) (by positivity)

end IterateBA50
#print axioms IterateBA50.iterate
