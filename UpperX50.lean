module
public import ReduceX50

@[expose] public section

/-! Uniform directed upper cuts, including pairs with overlap. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace UpperX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open TailX50

def Upper (G : Network V) (ℓ D : ℝ) :=
  ∀ S T : Finset V,
    4 * Fintype.card V * edges G S T ≤ 5 * exp ℓ * S.card * T.card +
      4 * D * ℓ * Fintype.card V * (S.card + (T.card:ℝ))

def failure (G : Network V) (d : ℕ) (ℓ : ℝ) :=
  Centred45.residual G (exp ℓ) ∧ ¬Upper G ℓ 1024 ∧ SparseM50.small 4 (1/(d:ℝ)^3) G

variable (H : Data (Fintype.card V) d ℓ)
include H

lemma witness (h : failure G d ℓ) :
    ∃ A B : Finset V, (64*(A.card+B.card) ≤ Fintype.card V ∧
      (Fintype.card V:ℝ)/(d:ℝ)^3 ≤ A.card+(B.card:ℝ)) ∧ high A B d ℓ G := by
  obtain ⟨hs,hf,hu⟩ := h
  unfold Upper at hf
  push Not at hf
  obtain ⟨A,B,hf⟩ := hf
  rw [H.log] at hf hs
  have hn := H.hn
  have he : high A B d ℓ G := by
    unfold high level
    field_simp
    linarith only [hf]
  exact ⟨A,B,ReduceX50.range H hs hu he,he⟩

theorem restricted :
    uniform d (fun G : Network V => failure G d ℓ) ≤
      exp (-(Fintype.card V*ℓ/(d:ℝ)^3)) := by
  refine le_trans (WitnessH50.pair (t:=-3*(Fintype.card V*ℓ/(d:ℝ)^3))
    (x:=3*ℓ) (y:=3*ℓ)
    (P:=fun A B => 64*(A.card+B.card) ≤ Fintype.card V ∧
      (Fintype.card V:ℝ)/(d:ℝ)^3 ≤ A.card+(B.card:ℝ))
    (f:=fun A B => high A B d ℓ) (fun _ => witness H) ?_) (exp_le_exp.mpr ?_)
  · intro A B h
    refine (tail H h.1).trans (exp_le_exp.mpr ?_)
    have hp := H.hℓ
    have h' := mul_le_mul_of_nonneg_right h.2 hp.le
    rw [div_mul_eq_mul_div] at h'
    linarith only [h',
      show 0 ≤ ℓ*(A.card+(B.card:ℝ)) by positivity]
  have hd := H.hd
  have hn := H.hn
  rw [exp_neg,show exp (3*ℓ) = (d:ℝ)^3 by
    rw [← H.log]; simpa using exp_natCast_mul 3 ℓ]
  field_simp
  linarith [H.hl]

theorem probability :
    uniform d (fun G : Network V => Centred45.residual G (exp ℓ) ∧ ¬Upper G ℓ 1024) ≤
      2*(d:ℝ)^3/Fintype.card V + exp (-(Fintype.card V*ℓ/(d:ℝ)^3)) := by
  refine le_trans (UnionH50.two d ?_) (add_le_add (AppliedM50.two H) (restricted H))
  intro G h
  exact or_iff_not_imp_left.mpr fun hu => ⟨h.1,h.2,not_not.mp hu⟩

end UpperX50
#print axioms UpperX50.restricted
#print axioms UpperX50.probability
