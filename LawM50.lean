module
public import AppliedM50

@[expose] public section

/-! Transfer graph implications on the support of the regular graph law. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace LawM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

variable {A₀ B₀ Q : Network V → Prop}

lemma mono (d : ℕ) (h : ∀ G : Network V, (∀ x, (G.nb x).card = d) → Q G → A₀ G) :
    uniform d Q ≤ uniform d A₀ := by
  have hs : (ensemble V d).filter Q ⊆ (ensemble V d).filter A₀ := by
    intro G hG
    obtain ⟨hG,hq⟩ := mem_filter.mp hG
    exact mem_filter.mpr ⟨hG,h G (EnsembleY50.mem.mp hG) hq⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _)

theorem combine (d : ℕ) (ha : uniform d (fun G => ¬A₀ G) ≤ a)
    (hb : uniform d (fun G => ¬B₀ G) ≤ b)
    (h : ∀ G : Network V, (∀ x, (G.nb x).card = d) → A₀ G → B₀ G → Q G) :
    uniform d (fun G => ¬Q G) ≤ a+b := by
  refine (mono (A₀:=fun G => ¬A₀ G ∨ ¬B₀ G) d ?_).trans
    ((UnionH50.two d (fun _ h => h)).trans (add_le_add ha hb))
  exact fun G reg hf => not_and_or.mp (fun t => hf (h G reg t.1 t.2))

end LawM50
#print axioms LawM50.combine
