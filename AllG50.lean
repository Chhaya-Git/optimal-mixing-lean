module
public import MarkovG50

@[expose] public section

/-! A common probability estimate for all small rooted witnesses used here. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace AllG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open ScopeH50 RootG50 SizeG50 Rare44

variable {P : Network V → V → Prop} {Q : Network V → Prop}
variable (H : Data (Fintype.card V) d ℓ) (hf : m+t ≤ 30) (ht : 0 < t)
include H hf ht

lemma sum :
    (∑ g : V, uniform d (fun G => witness G g m t)) ≤ cost (Fintype.card V) d m t := by
  have hd := Nat.cast_pos.mp H.hd
  have hn := TinyM50.order H
  have he : 1000 ≤ d := by exact_mod_cast H.hl.trans H.high
  have hu : 120 ≤ Fintype.card V*d :=
    (by omega : 120 ≤ Fintype.card V).trans (Nat.le_mul_of_pos_right _ hd)
  exact SizeG50.sum hd hn (by omega) ht

theorem any (h : ∀ G, Q G → ∃ g, witness G g m t) :
    uniform d Q ≤ cost (Fintype.card V) d m t := by
  refine le_trans (UnionH50.union d univ (fun g G => witness G g m t) ?_) (AllG50.sum H hf ht)
  intro G hG
  obtain ⟨v,hv⟩ := h G hG
  exact ⟨v,mem_univ _,hv⟩

theorem many {a : ℝ} (ha : 0 < a) (h : ∀ G g, P G g → witness G g m t) :
    uniform d (fun G => a < mass (P G)) ≤ cost (Fintype.card V) d m t/a := by
  refine (MarkovG50.markov d P ha).trans (div_le_div_of_nonneg_right
    (le_trans ?_ (AllG50.sum H hf ht)) ha.le)
  exact sum_le_sum fun g _ => LawM50.mono d (fun G _ => h G g)

end AllG50
#print axioms AllG50.any
#print axioms AllG50.many
