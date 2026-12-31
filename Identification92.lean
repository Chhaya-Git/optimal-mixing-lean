module
public import Single92
public import Release90

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset BitsT50 MissT50 EdgesT50 HolesT50

private lemma sole_card {E : Type*} {S T : Finset E} (ht : T ⊆ S) (s : Bits E) :
    sole S T s ↔ (S.filter (fun e => s e = true)).card = 1 ∧
      (T.filter (fun e => s e = true)).card = 1 := by
  constructor
  · rintro ⟨e,he,hs,hm⟩
    have h (D : Finset E) (hd : D ⊆ S) (he' : e ∈ D) :
        (D.filter fun k => s k = true).card = 1 := by
      refine card_eq_one.mpr ⟨e, ?_⟩
      ext k
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hk,ho⟩
        by_contra hn
        exact Bool.false_ne_true ((hm k (mem_erase.mpr ⟨hn,hd hk⟩)).symm.trans ho)
      · rintro rfl
        exact ⟨he',hs⟩
    exact ⟨h S (Subset.refl _) (ht he), h T ht he⟩
  · rintro ⟨hS,hT⟩
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T.filter (fun e => s e = true)).card by omega)
    obtain ⟨ht',hs⟩ := mem_filter.mp he
    have h₁ := card_eq_one.mp hS
    obtain ⟨j,hj⟩ := h₁
    have hmem : e ∈ S.filter (fun k => s k = true) := mem_filter.mpr ⟨ht ht',hs⟩
    rw [hj, mem_singleton] at hmem
    subst j
    refine ⟨e,ht',hs,?_⟩
    intro k hk
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    cases h : s k with
    | false => rfl
    | true =>
      have hmem : k ∈ S.filter (fun j => s j = true) := mem_filter.mpr ⟨hk,h⟩
      rw [hj, mem_singleton] at hmem
      exact (hne hmem).elim

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- Counting successful edge bits to a restricted colour class amounts
to counting the corresponding neighbours in the realised graph. -/
private lemma hole_count (c : V → α) (F : Finset V) (x : V) (i : α) (s : Sample V) :
    ((holes c F (x,i)).filter fun e => s e = true).card =
      Penalty87.neighbourFlexible (graph s) c F x i := by
  unfold holes Penalty87.neighbourFlexible
  rw [filter_image, card_image_of_injective _ (EdgesT50.inj x)]
  congr 1
  ext y
  simp only [bucket, mem_filter, mem_erase, edge]
  tauto

theorem sole_iff (c : V → α) (F : Finset V) (x : V) (i : α) (s : Sample V) :
    sole (holes c univ (x,i)) (holes c F (x,i)) s ↔
      Penalty87.neighbourCount (graph s) c x i = 1 ∧
      Penalty87.neighbourFlexible (graph s) c F x i = 1 := by
  have ht : holes c F (x,i) ⊆ holes c univ (x,i) := by
    apply image_mono
    intro y hy
    simp only [bucket, mem_erase, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.1,hy.2.2⟩
  rw [sole_card ht, hole_count, hole_count]
  simp [Penalty87.neighbourCount, Penalty87.neighbourFlexible]

theorem absent_iff (c : V → α) (x : V) (i : α) (s : Sample V) :
    miss (holes c univ (x,i)) s ↔ Penalty87.neighbourCount (graph s) c x i = 0 := by
  rw [HolesT50.miss_iff, Penalty87.neighbourCount, card_eq_zero]
  simp [eq_empty_iff_forall_notMem, ne_comm]

end PaperB.Tables92

#print axioms PaperB.Tables92.sole_iff
#print axioms PaperB.Tables92.absent_iff
