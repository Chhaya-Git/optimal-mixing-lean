module
public import ManyStep145

@[expose] public section

/-! A union bound for adaptive failure events. If at least 2r vertices fail,
at least r failures are among the vertices with r or more still to be exposed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50
set_option maxHeartbeats 260000
variable {n d m : ℕ}

theorem many145 {p : ℝ} (hp : 0 ≤ p) (P : Fin n → Deals (Fin n) d m → Prop)
    (r : ℕ) (h : ∀ v : Fin n, v.val + r ≤ n → ∀ S : Finset (Fin n), (∀ x ∈ S, x < v) →
      prob (fun e => (∀ x ∈ S, P x e) ∧ P v e) ≤ p * prob (fun e => ∀ x ∈ S, P x e)) :
    prob (fun e => 2*r ≤ (univ.filter fun v => P v e).card) ≤ (n.choose r:ℝ)*p^r := by
  let W := powersetCard r (univ.filter (fun v : Fin n => v.val+r ≤ n))
  let F := fun S : Finset (Fin n) => univ.filter (fun e => ∀ x ∈ S, P x e)
  have hw : W.card ≤ n.choose r := by
    have hu : W ⊆ powersetCard r (univ : Finset (Fin n)) := by
      intro S hs
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩
    simpa only [card_powersetCard,card_univ,Fintype.card_fin] using card_le_card hu
  have hi : (univ.filter fun e => 2*r ≤ (univ.filter fun v => P v e).card) ⊆ W.biUnion F := by
    intro e he
    obtain ⟨S,hS,hc,hv⟩ := early145 _ (mem_filter.mp he).2
    have hW : S ∈ W := mem_powersetCard.mpr ⟨fun v hh => mem_filter.mpr
      ⟨mem_univ _,hv v hh⟩,hc⟩
    exact mem_biUnion.mpr ⟨S,hW,mem_filter.mpr ⟨mem_univ _,fun v hh => (mem_filter.mp (hS hh)).2⟩⟩
  have hcc := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hi).trans card_biUnion_le)
  rw [prob_cast145]
  refine (div_le_div_of_nonneg_right hcc (Nat.cast_nonneg (Fintype.card (Deals (Fin n) d m)))).trans ?_
  rw [Nat.cast_sum,sum_div]
  calc
    _ ≤ ∑ _ ∈ W, p^r := by
      apply sum_le_sum
      intro S hs
      obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
      have hh := product145 hp P r h S (fun v hv => (mem_filter.mp (hS hv)).2)
      rw [prob_cast145,hc] at hh
      exact hh
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (pow_nonneg hp _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.many145
