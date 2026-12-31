module
public import RatioBB50

@[expose] public section

/-! At every intermediate colouring the active palette excludes the settled target classes. Only the original prescriptions can impose personal bans. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace StageBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open ClearBB50

structure Stage (U S : Finset V) (A B : Finset C) (s t : G.State C) : Prop where
  subset : S ⊆ U
  palette : A ⊆ B
  ratio : Fintype.card C + 5*A.card ≤ 5*B.card
  size : shrink (Fintype.card V) (Fintype.card C) S.card B.card
  current : ∀ x ∈ S, s.val x ∈ B
  target : ∀ x ∈ S, t.val x ∈ A
  fixed : ∀ x ∉ S, s.val x = t.val x
  settled : ∀ x ∈ U, x ∉ S → t.val x ∉ B

def lists (S : Finset V) (B : Finset C) (s : G.State C) (i : C) (x : V) :=
  (legal G Sᶜ s.val B x).erase i

variable (P : Stage U S A B s t)
include P

lemma smaller (x : V) (i : C) :
    B \ lists S B s i x ⊆ insert i ((G.nb x ∩ Uᶜ).image s.val) := by
  intro j hj
  obtain ⟨hb,hf⟩ := mem_sdiff.mp hj
  by_cases he : j = i
  · exact mem_insert.mpr (Or.inl he)
  have hn : ¬∀ y ∈ G.nb x, y ∈ Sᶜ → s.val y ≠ j :=
    fun h => hf (mem_erase.mpr ⟨he,PartialZ50.mem.mpr ⟨hb,h⟩⟩)
  push Not at hn
  obtain ⟨y,hy,hs,rfl⟩ := hn
  have hu : y ∉ U := by
    intro h
    exact P.settled y h (mem_compl.mp hs) ((P.fixed y (mem_compl.mp hs)) ▸ hb)
  exact mem_insert_of_mem (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,mem_compl.mpr hu⟩,rfl⟩)

theorem clear (H : Conditions G C d ℓ)
    (hc : sparseClosed G.nb h Uᶜ) (hh : h+4 ≤ threshold ℓ) (i : C) :
    ∃ a, ReflTransGen (G.move U) s a ∧ (∀ x ∉ S, a.val x = t.val x) ∧
      ∀ x ∈ S, a.val x ∈ B.erase i := by
  have he : Problem G S s.val B (lists S B s i) d ℓ := by
    refine ⟨H,fun x _ y hy _ => s.property x y hy,P.current,P.size,?_⟩
    intro x hx
    have hu := hc x (notMem_compl.mpr (P.subset hx))
    have hs := (card_le_card (smaller P x i)).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
    omega
  obtain ⟨a,hr,ho,ha⟩ := ClearBB50.clear P.subset
    (fun _ _ => notMem_erase _ _) he (fun _ _ => erase_subset _ _)
  exact ⟨a,hr,fun x hx => (ho x hx).trans (P.fixed x hx),ha⟩

end StageBB50
#print axioms StageBB50.clear
