module
public import StageBB50

@[expose] public section

/-! Assign an entire target colour class once its colour has been cleared. The remaining stage satisfies the same hypotheses. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace AssignBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open ClearBB50 StageBB50

variable (P : Stage U S A B s t)
include P

lemma assign (i : C) (ho : ∀ x ∉ S, a.val x = t.val x)
    (ha : ∀ x ∈ S, a.val x ∈ B.erase i) :
    let Y := group S t.val i
    ∃ b, ReflTransGen (G.move U) a b ∧ (∀ x ∈ Y, b.val x = t.val x) ∧
      ∀ x ∉ Y, b.val x = a.val x := by
  let Y := group S t.val i
  have he : ∀ x ∈ Y, ∀ y ∈ G.nb x, a.val y ≠ t.val x := by
    intro x hx y hy
    by_cases hh : y ∈ S
    · rw [(ClearBB50.mem.mp hx).2]
      exact (mem_erase.mp (ha y hh)).1
    rw [ho y hh]
    exact (t.property x y hy).symm
  refine SetBB50.path (Y:=Y) (τ:=t.val) ((filter_subset _ _).trans P.subset)
    (fun x _ y h _ => t.property x y h) (fun x hx y hy _ => he x hx y hy) ?_
  intro T ht hn
  obtain ⟨x,hx⟩ := hn
  exact ⟨x,hx,fun y hy _ => he x (ht hx) y hy⟩

theorem step (H : Conditions G C d ℓ) (hc : sparseClosed G.nb h Uᶜ)
    (hh : h+4 ≤ threshold ℓ) (hs : S.Nonempty) :
    ∃ S' A' B' b, S' ⊂ S ∧ ReflTransGen (G.move U) s b ∧ Stage U S' A' B' b t := by
  obtain ⟨i,hi,hn,hy⟩ := RatioBB50.largest P.target hs
  obtain ⟨a,hr,ho,ha⟩ := StageBB50.clear P H hc hh i
  obtain ⟨b,hq,hb,hb'⟩ := assign P i ho ha
  let Y := group S t.val i
  have hu : Y ⊆ S := filter_subset _ _
  have he := P.palette hi
  refine ⟨S \ Y,A.erase i,B.erase i,b,?_,hr.trans hq,
    ⟨sdiff_subset.trans P.subset,erase_subset_erase _ P.palette,?_,
      RatioBB50.next hi he P.ratio P.size hy hu,?_,?_,?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := hn
    exact (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hu hx,fun h => (mem_sdiff.mp h).2 hx⟩
  · have hp := P.ratio
    have hv := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    have hw := card_pos.mpr (show B.Nonempty from ⟨i,he⟩)
    rw [card_erase_of_mem hi,card_erase_of_mem he]
    omega
  · intro x hx
    rw [hb' x (mem_sdiff.mp hx).2]
    exact ha x (mem_sdiff.mp hx).1
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun hz => hn (ClearBB50.mem.mpr ⟨hx,hz⟩),P.target x hx⟩
  · intro x hx
    by_cases hY : x ∈ Y
    · exact hb x hY
    exact (hb' x hY).trans (ho x (fun h => hx (mem_sdiff.mpr ⟨h,hY⟩)))
  intro x hx hn hf
  by_cases hh : x ∈ S
  · exact hn (mem_sdiff.mpr ⟨hh,fun he => (mem_erase.mp hf).1 (ClearBB50.mem.mp he).2⟩)
  exact P.settled x hx hh (mem_erase.mp hf).2

end AssignBB50
#print axioms AssignBB50.step
