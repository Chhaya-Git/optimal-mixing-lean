module
public import Main97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset

/-- Strictly fewer than k neighbours on average in each induced
subgraph guarantee a vertex with fewer than k neighbours there. -/
theorem degeneracy {V : Type*} (G : Network V) (T : Finset V) {k : ℕ}
    (h : ∀ U ⊆ T, U.Nonempty → ∑ x ∈ U, (G.nb x ∩ U).card < k*U.card) :
    ∀ U ⊆ T, U.Nonempty → ∃ x ∈ U, (G.nb x ∩ U).card < k := by
  intro U hu hne
  by_contra! hl
  apply (h U hu hne).not_ge
  exact le_trans (by rw [sum_const, smul_eq_mul, mul_comm]) (sum_le_sum hl)

/-- Remove a vertex of small degree and restore it after colouring
the remaining vertices. Values outside T are unrestricted. -/
theorem greedy {V C : Type*} [DecidableEq C] [Nonempty C]
    (G : Network V) (T : Finset V) (A : V → Finset C) {k : ℕ}
    (ha : ∀ x ∈ T, k ≤ (A x).card)
    (hd : ∀ U ⊆ T, U.Nonempty → ∃ x ∈ U, (G.nb x ∩ U).card < k) :
    ∃ t : V → C, (∀ x ∈ T, t x ∈ A x) ∧
      (∀ x ∈ T, ∀ y ∈ G.nb x, y ∈ T → t y ≠ t x) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with ht | ht
    · subst T
      exact ⟨fun _ => Classical.ofNonempty, by simp⟩
    obtain ⟨x,hx,hk⟩ := hd T (Subset.refl _) ht
    have hs := erase_subset x T
    obtain ⟨t,hl,he⟩ := ih _ (erase_ssubset hx)
      (fun y hy => ha y (hs hy)) (fun U hu => hd U (hu.trans hs))
    have free : ∃ i ∈ A x, i ∉ (G.nb x ∩ T).image t := by
      by_contra! h
      exact (hk.trans_le (ha x hx)).not_ge
        ((card_le_card (show A x ⊆ (G.nb x ∩ T).image t from fun _ hi => h _ hi)).trans
          card_image_le)
    obtain ⟨i,hi,hfree⟩ := free
    have ok (y : V) (hy : y ∈ G.nb x) (hT : y ∈ T) : t y ≠ i :=
      fun h => hfree (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,hT⟩,h⟩)
    refine ⟨fun y => if y = x then i else t y, ?_, ?_⟩
    · intro y hy
      by_cases h : y = x
      · subst y
        simpa using hi
      simp only [ite_eq_right h]
      exact hl _ (mem_erase.mpr ⟨h,hy⟩)
    intro v hv y hy hT
    by_cases h : v = x
    · subst v
      have hne : y ≠ x := by rintro rfl; exact G.loopless _ hy
      simpa [hne] using ok y hy hT
    simp only [ite_eq_right h]
    by_cases h' : y = x
    · subst y
      simpa using (ok v ((G.sym v x).mp hy) hv).symm
    rw [ite_eq_right h']
    exact he _ (mem_erase.mpr ⟨h,hv⟩) y hy (mem_erase.mpr ⟨h',hT⟩)

theorem greedy_sum {V C : Type*} [DecidableEq C] [Nonempty C]
    (G : Network V) (T : Finset V) (A : V → Finset C) {k : ℕ}
    (ha : ∀ x ∈ T, k ≤ (A x).card)
    (h : ∀ U ⊆ T, U.Nonempty → ∑ x ∈ U, (G.nb x ∩ U).card < k*U.card) :
    ∃ t : V → C, (∀ x ∈ T, t x ∈ A x) ∧
      (∀ x ∈ T, ∀ y ∈ G.nb x, y ∈ T → t y ≠ t x) :=
  greedy G T A ha (degeneracy G T h)

end PaperB.Clear97
#print axioms PaperB.Clear97.degeneracy
#print axioms PaperB.Clear97.greedy
#print axioms PaperB.Clear97.greedy_sum
