module
public import RegularB50

@[expose] public section

/-! Both ordinary and marked lists are full outside the closed
neighbourhood used in RegularB50. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace PinnedB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open BulkB50 RegularB50 Moves49
variable {p : ℕ} (D : geometry A ℓ p)
include D

lemma ordinary (U : Finset V) (h : U.card ≤ p) (x : V) (i : A.State C)
    (S : Finset V) (hS : S ⊆ A.nb x \ U) :
    regular (Free45.cut A (U.erase x)) (Free45.lists A U x i S) ℓ x := by
  refine regularity D (U.erase x) (card_erase_le.trans h) x _ ?_
  intro v hv
  obtain ⟨_,he⟩ := outside hv
  have hs : v ∉ S := fun h => he x ((A.sym _ _).mp (mem_sdiff.mp (hS h)).1)
    (mem_insert_self _ _)
  unfold Free45.lists
  split_ifs
  · rfl
  exact filter_true_of_mem fun _ _ => ⟨fun y hy hu => (he y hy (mem_insert_of_mem hu)).elim,
    fun h => (hs h).elim⟩

lemma marked (U : Finset V) (h : Uᶜ.card ≤ p) (i : A.State C) (x : V)
    (a : ↥(Pins50.lists A U i x)) :
    regular (Pins50.free A U) (mark (Pins50.free A U) (Pins50.lists A U i) x a) ℓ x := by
  refine regularity D Uᶜ h x _ ?_
  intro v hv
  obtain ⟨_,he⟩ := outside hv
  have hs : v ∉ (Pins50.free A U).nb x := fun h =>
    he x ((A.sym _ _).mp (Pins50.sub _ _ _ h)) (mem_insert_self _ _)
  rw [mark,ite_eq_right hs,Pins50.lists]
  split_ifs
  · exact filter_true_of_mem fun _ _ y hy hu =>
      (he y hy (mem_insert_of_mem (mem_compl.mpr hu))).elim
  rfl

end PinnedB50
#print axioms PinnedB50.ordinary
#print axioms PinnedB50.marked
