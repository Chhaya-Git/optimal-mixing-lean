module
public import Cover98
public import Cut98
public import UpperX50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

open EnsembleY50 ScopeH50
variable [Fintype V]

def thin98 (d : ℕ) (ℓ ε : ℝ) (G : Network V) : Prop :=
  SparseM50.small 4 (1/(d:ℝ)^3) G ∧
    ∀ X Y : Finset V, 64*(X.card+Y.card) ≤ Fintype.card V →
      (Fintype.card V:ℝ)/(d:ℝ)^3 ≤ X.card+(Y.card:ℝ) →
      (X.card:ℝ) ≤ Fintype.card V/(d:ℝ) →
      edges G X Y ≤ ε*ℓ*(X.card+(Y.card:ℝ))

/-- Union bound for small directed cuts with overlaps. -/
theorem thin98_union (H : Data (Fintype.card V) d ℓ) (hc : 0 < c)
    (he : exp (128/c) ≤ ℓ) :
    uniform d (fun G : Network V => ¬ thin98 d ℓ c G) ≤
      3*(d:ℝ)^3/Fintype.card V := by
  let P := fun X Y : Finset V => 64*(X.card+Y.card) ≤ Fintype.card V ∧
      (Fintype.card V:ℝ)/(d:ℝ)^3 ≤ X.card+(Y.card:ℝ) ∧
      (X.card:ℝ) ≤ Fintype.card V/(d:ℝ)
  let fail := fun G : Network V => ∃ X Y, P X Y ∧ c*ℓ*(X.card+(Y.card:ℝ)) < edges G X Y
  have hd := H.hd
  have hn := H.hn
  have hℓ := H.hℓ
  have hfail : uniform d fail ≤ exp (-(Fintype.card V*ℓ/(d:ℝ)^3)) := by
    refine le_trans (WitnessH50.pair (t:=-3*(Fintype.card V*ℓ/(d:ℝ)^3))
      (x:=3*ℓ) (y:=3*ℓ) (P:=P)
      (f:=fun X Y G => c*ℓ*(X.card+(Y.card:ℝ)) < edges G X Y)
      (fun _ h => h) ?_) (exp_le_exp.mpr ?_)
    · intro X Y h
      refine (cut98 H hc he X Y h.2.2 h.1).trans (exp_le_exp.mpr ?_)
      have h' := mul_le_mul_of_nonneg_right h.2.1 hℓ.le
      rw [div_mul_eq_mul_div] at h'
      linarith only [h',show 0 ≤ ℓ*(X.card+(Y.card:ℝ)) by positivity]
    rw [exp_neg,show exp (3*ℓ) = (d:ℝ)^3 by
      rw [← H.log]; simpa using exp_natCast_mul 3 ℓ]
    field_simp
    linarith [H.hl]
  have hexp : exp (-(Fintype.card V*ℓ/(d:ℝ)^3)) ≤ (d:ℝ)^3/Fintype.card V := by
    rw [exp_neg, ← inv_div (Fintype.card V:ℝ) ((d:ℝ)^3)]
    refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
    exact (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hn.le (show 1 ≤ ℓ by linarith [H.hl])) (show 0 ≤ (d:ℝ)^3 by positivity)).trans
        (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
  refine le_trans (UnionH50.two d ?_) ((add_le_add (AppliedM50.two H)
    (hfail.trans hexp)).trans_eq (by ring))
  intro G h
  apply or_iff_not_imp_left.mpr
  intro hu
  by_contra hno
  exact h ⟨not_not.mp hu, fun X Y h₁ h₂ h₃ =>
    le_of_not_gt (fun ht => hno ⟨X,Y,⟨h₁,h₂,h₃⟩,ht⟩)⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.thin98_union
