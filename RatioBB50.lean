module
public import ClearBB50

@[expose] public section

/-! Removing a largest remaining target class preserves the admissible palette ratio. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace RatioBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open ClearBB50
omit [Fintype V] [Fintype C]

lemma arithmetic {n q v b a y : ℝ} (hn : 0 ≤ n) (hq : 0 ≤ q)
    (hv : 1 ≤ v) (hb : q+5*v ≤ 5*b)
    (hs : (n+4*a)*q ≤ 5*b*n) (hy : a ≤ v*y) :
    (n+4*(a-y))*q ≤ 5*(b-1)*n := by
  apply le_of_mul_le_mul_right _ (by linarith : 0 < v)
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_right hb hn,mul_le_mul_of_nonneg_right hy hq]

lemma next {A B : Finset C} (hi : i ∈ A) (he : i ∈ B)
    (hb : q+5*A.card ≤ 5*B.card) (hs : shrink n q S.card B.card)
    (hy : S.card ≤ A.card * Y.card) (hu : Y ⊆ S) :
    shrink n q (S \ Y).card (B.erase i).card := by
  have hv := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  have hk := card_pos.mpr (show B.Nonempty from ⟨i,he⟩)
  rw [shrink,card_sdiff_of_subset hu,card_erase_of_mem he,Nat.cast_sub (card_le_card hu),
    Nat.cast_sub hk,Nat.cast_one]
  refine arithmetic (v:=(A.card:ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_ hs ?_
  · exact_mod_cast (show 1 ≤ A.card from hv)
  · exact_mod_cast hb
  exact_mod_cast hy

theorem largest (h : ∀ x ∈ S, σ x ∈ A) (hs : S.Nonempty) :
    ∃ i ∈ A, (group S σ i).Nonempty ∧ S.card ≤ A.card*(group S σ i).card := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi,he⟩ := exists_max_image A (fun j => (group S σ j).card) ⟨σ x,h x hx⟩
  refine ⟨i,hi,card_pos.mp ((card_pos.mpr (show (group S σ (σ x)).Nonempty from
    ⟨x,ClearBB50.mem.mpr ⟨hx,rfl⟩⟩)).trans_le (he _ (h x hx))),?_⟩
  have ht : ∑ j ∈ A, (group S σ j).card = S.card := by
    simpa only [group,sum_const,smul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  exact ht.symm.le.trans ((sum_le_sum he).trans_eq (by rw [sum_const,smul_eq_mul]))

end RatioBB50
#print axioms RatioBB50.next
#print axioms RatioBB50.largest
