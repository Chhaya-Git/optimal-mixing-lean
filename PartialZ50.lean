module
public import BudgetZ50

@[expose] public section

/-! Partial colourings, legal lists and the elementary greedy colouring principle. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace PartialZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
variable {S T : Finset V} {x : V} {L : V → Finset C}

def proper (G : Network V) (S : Finset V) (σ : V → C) :=
  ∀ x ∈ S, ∀ y ∈ G.nb x, y ∈ S → σ x ≠ σ y

def legal (G : Network V) (S : Finset V) (σ : V → C) (B : Finset C) (x : V) :=
  B \ ((G.nb x ∩ S).image σ)

omit [Fintype V] [Fintype C] in
lemma mem : i ∈ legal G S σ B x ↔ i ∈ B ∧ ∀ y ∈ G.nb x, y ∈ S → σ y ≠ i := by
  simp [legal,not_and]

omit [Fintype V] [Fintype C] in
lemma card (G : Network V) (S : Finset V) (σ : V → C) (B : Finset C) (x : V) :
    B.card ≤ (legal G S σ B x).card + (G.nb x ∩ S).card :=
  card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)

omit [Fintype V] [Fintype C] in
lemma put (h : proper G (S.erase x) σ) (hi : i ∈ legal G (S.erase x) σ B x) :
    proper G S (Function.update σ x i) := by
  intro a ha b hb hb'
  have hn : a ≠ b := by rintro rfl; exact G.loopless _ hb
  by_cases he : a = x
  · subst a
    rw [Function.update_self,Function.update_of_ne hn.symm]
    exact ((mem.mp hi).2 b hb (mem_erase.mpr ⟨hn.symm,hb'⟩)).symm
  rw [Function.update_of_ne he]
  by_cases hu : b = x
  · subst b
    rw [Function.update_self]
    exact (mem.mp hi).2 a ((G.sym _ _).mp hb) (mem_erase.mpr ⟨hn,ha⟩)
  rw [Function.update_of_ne hu]
  exact h a (mem_erase.mpr ⟨he,ha⟩) b hb (mem_erase.mpr ⟨hu,hb'⟩)

omit [Fintype V] [Fintype C] in
theorem greedy [Nonempty C] (h : ∀ T ⊆ S, T.Nonempty →
    ∃ x ∈ T, (G.nb x ∩ T).card < (L x).card) :
    ∃ σ : V → C, proper G S σ ∧ ∀ x ∈ S, σ x ∈ L x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hc⟩ := h S (Subset.refl _) hn
      obtain ⟨σ,hσ,hl⟩ := ih _ (erase_ssubset hx)
        (fun _ ht => h _ (ht.trans (erase_subset _ _)))
      have hd := card G (S.erase x) σ (L x) x
      have hu := card_le_card (inter_subset_inter (Subset.refl (G.nb x)) (erase_subset x S))
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (legal G (S.erase x) σ (L x) x).card by omega)
      refine ⟨Function.update σ x i,put hσ hi,?_⟩
      intro y hy
      by_cases he : y = x
      · subst y; rw [Function.update_self]; exact (mem.mp hi).1
      rw [Function.update_of_ne he]
      exact hl y (mem_erase.mpr ⟨he,hy⟩)
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => Classical.ofNonempty,by simp [proper],by simp⟩

theorem dummy (hd : ∀ v, (G.nb v).card = d) :
    ∃ τ : V → Fin (d+1), G.proper τ := by
  obtain ⟨τ,hτ,_⟩ := greedy (G:=G) (S:=univ) (L:=fun _ => (univ:Finset (Fin (d+1)))) (by
    intro A _ hA
    obtain ⟨x,hx⟩ := hA
    exact ⟨x,hx,by rw [card_univ,Fintype.card_fin]
                   exact Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans (hd x).le)⟩)
  exact ⟨τ,fun _ _ he => hτ _ (mem_univ _) _ he (mem_univ _)⟩

end PartialZ50
#print axioms PartialZ50.greedy
#print axioms PartialZ50.dummy
