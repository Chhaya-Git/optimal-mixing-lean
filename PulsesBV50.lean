module
public import FixedBV50
public import SpikesBV50

@[expose] public section

/-! Uniform clipped estimates for all admissible sparse integer vectors. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace PulsesBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open SpikesBV50 GridBS50 BudgetBV50 ScoreBV50 FixedBV50

def event (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  ∀ f : V → ℝ, Spike f d ℓ →
    score G (zeros f) d (ℓ^6) f ≤ level (Fintype.card V) f

def breach (d : ℕ) (ℓ : ℝ) (u : V → Label (alphabet d ℓ)) (G : Network V) :=
  let f := GridBS50.val ∘ u
  Spike f d ℓ ∧ (∀ x ∈ zeros f, u x=emptyLabel _) ∧
    level (Fintype.card V) f < score G (zeros f) d (ℓ^6) f

variable (H : Range (Fintype.card V) d q ℓ) (h : Fintype.card V*d=2*m)
include H h

lemma fixed (u : V → Label (alphabet d ℓ)) :
    uniform d (breach d ℓ u) ≤
      exp (-(5*bound (Fintype.card V) ℓ) - 8*ℓ*(WordsBP50.support (emptyLabel _) u).card) := by
  let f := GridBS50.val ∘ u
  by_cases hw : ∃ G, breach d ℓ u G
  case neg =>
    push Not at hw
    simp [uniform,hw,(exp_pos _).le]
  obtain ⟨_,W,ho,_⟩ := hw
  have hm := SpikesBV50.support H W
  have he : WordsBP50.support (emptyLabel _) u ⊆ (zeros f)ᶜ := by
    intro x hx
    simp only [WordsBP50.support,mem_filter] at hx
    exact mem_compl.mpr fun hz => hx.2 (ho x hz)
  have ha (i : Label (alphabet d ℓ)) : |GridBS50.val i| ≤ cap d ℓ :=
    (GridBS50.limit i).trans (Nat.floor_le (by unfold cap; positivity))
  refine (LawM50.mono d (fun _ _ h => h.2.2)).trans
    ((FixedBV50.regular H h (SpikesBV50.size H) ha hm.1 W.norm ho).trans ?_)
  exact exp_le_exp.mpr (by linarith only [(mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card he)) (show 0 ≤ 8*ℓ from mul_nonneg (by norm_num) H.data.hℓ.le)).trans hm.2])

theorem probability :
    uniform d (fun G : Network V => ¬event d ℓ G) ≤
      exp (-(4*bound (Fintype.card V) ℓ)) := by
  refine (WordsBP50.union d (emptyLabel _) (8*ℓ) (breach d ℓ) ?_ (fixed H h)).trans ?_
  · intro G hg
    unfold event at hg
    push Not at hg
    obtain ⟨f,W,hf⟩ := hg
    obtain ⟨u,rfl,hu⟩ := SpikesBV50.encode W
    exact ⟨u,W,hu,hf⟩
  apply exp_le_exp.mpr
  linarith only [PayBP50.support H (SpikesBV50.size H),BudgetBV50.floor H,
    show 0 ≤ PayBP50.floor (Fintype.card V) d by unfold PayBP50.floor; positivity]

end PulsesBV50
#print axioms PulsesBV50.probability
