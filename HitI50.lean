module
public import PrescribedI50

@[expose] public section

/-! A set of potential edges contains t actual edges only if one of its t-subsets is fully present. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace HitI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ExtraI50 EnsembleY50
variable {s t : ℕ}

def many (F : Links V) (t : ℕ) (G : Network V) := t ≤ (encode G ∩ F).card

theorem tail (F : Links V) (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (ht : 4*t ≤ Fintype.card V*d) :
    uniform d (many F t) ≤ (F.card.choose t:ℝ)*(4*(d:ℝ)/Fintype.card V)^t := by
  have hv : ∀ G, many F t G → ∃ D ∈ F.powersetCard t, contains D G := by
    intro G hG
    obtain ⟨D,_,hs,he⟩ := exists_subsuperset_card_eq (empty_subset (encode G ∩ F))
      (by simp : (∅ : Links V).card ≤ t) hG
    exact ⟨D,mem_powersetCard.mpr ⟨hs.trans inter_subset_right,he⟩,hs.trans inter_subset_left⟩
  refine (UnionH50.union d _ _ hv).trans ?_
  have hh : ∀ D ∈ F.powersetCard t, uniform d (contains D) ≤ (4*(d:ℝ)/Fintype.card V)^t := by
    intro D hD
    rw [← (mem_powersetCard.mp hD).2] at ht ⊢
    exact PrescribedI50.power hd hn ht
  refine le_trans (sum_le_sum hh) (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_powersetCard]

end HitI50
#print axioms HitI50.tail
