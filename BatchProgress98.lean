module
public import Clear97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93

variable {V C : Type*} [DecidableEq C] {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank b : C} {S J W : Finset V}

/-- Even if the closure contains further users, clearing the entire
closure cannot introduce a new user, and removes at least one. -/
theorem batch_decrease98 (hj : J ⊆ users S s b) (hne : J.Nonempty)
    (hjw : J ⊆ W) (hw : W ⊆ S) (hclear : ∀ x ∈ W, t x ≠ b)
    (hoff : ∀ x ∉ W, t x = s x) :
    (users S t b).card < (users S s b).card ∧ (∀ x ∉ S, t x = s x) := by
  refine ⟨card_lt_card ⟨?_, ?_⟩, fun x hx => hoff x (mt (@hw x) hx)⟩
  · intro x hx
    obtain ⟨hxs,hb⟩ := mem_filter.mp hx
    have hn : x ∉ W := fun h => hclear x h hb
    exact mem_filter.mpr ⟨hxs,(hoff x hn).symm.trans hb⟩
  · intro hsub
    obtain ⟨x,hx⟩ := hne
    exact hclear x (hjw hx) (mem_filter.mp (hsub (hj hx))).2

/-- Any strict decrease available at every reachable state suffices. -/
theorem batch_finish98 (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S : Finset V)
    (step : ∀ t, Reach G blank A s t → (users S t b).Nonempty →
      ∃ v, Reach G blank A t v ∧ (users S v b).card < (users S t b).card) :
    ∃ v, Reach G blank A s v ∧ (∀ x ∈ S, v x ≠ b) := by
  suffices aux : ∀ n : ℕ, ∀ t, Reach G blank A s t → (users S t b).card = n →
      ∃ v, Reach G blank A s v ∧ (∀ x ∈ S, v x ≠ b) from
    aux _ s Relation.ReflTransGen.refl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht he
    by_cases hn : (users S t b).Nonempty
    · obtain ⟨v,hv,hlt⟩ := step t ht hn
      exact ih _ (hlt.trans_eq he) v (ht.trans hv) rfl
    · exact ⟨t,ht,fun x hx hb => hn ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩⟩

/-- A singleton batch always fits once the integer capacity is positive. -/
theorem batch_choose98 {n d : ℝ} (hu : (users S s b).Nonempty)
    (hk : 1 ≤ ⌊n/d^6⌋₊) :
    ∃ J : Finset V, J ⊆ users S s b ∧ J.Nonempty ∧ J.card ≤ ⌊n/d^6⌋₊ := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨{x},singleton_subset_iff.mpr hx, singleton_nonempty x, by simpa using hk⟩

/-- With an exterior prescription, only apply the batch construction
at states agreeing with the initial assignment outside S. -/
theorem batch_progress98 (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S : Finset V) {n d : ℝ} (hk : 1 ≤ ⌊n/d^6⌋₊)
    (step : ∀ t, Reach G blank A s t → (∀ x ∉ S, t x = s x) →
      ∀ J ⊆ users S t b, J.Nonempty → J.card ≤ ⌊n/d^6⌋₊ →
      ∃ W v, J ⊆ W ∧ W ⊆ S ∧ Reach G blank A t v ∧
        (∀ x ∈ W, v x ≠ b) ∧ (∀ x ∉ W, v x = t x)) :
    ∃ v, Reach G blank A s v ∧ (∀ x ∈ S, v x ≠ b) ∧ (∀ x ∉ S, v x = s x) := by
  suffices aux : ∀ k : ℕ, ∀ t, Reach G blank A s t → (∀ x ∉ S, t x = s x) →
      (users S t b).card = k →
      ∃ v, Reach G blank A s v ∧ (∀ x ∈ S, v x ≠ b) ∧ (∀ x ∉ S, v x = s x) from
    aux _ s Relation.ReflTransGen.refl (fun _ _ => rfl) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t ht ho he
    by_cases hn : (users S t b).Nonempty
    · obtain ⟨J,hj,hne,hc⟩ := batch_choose98 hn hk
      obtain ⟨W,v,hjw,hw,hv,hclear,hoff⟩ := step t ht ho J hj hne hc
      obtain ⟨hlt,hext⟩ := batch_decrease98 hj hne hjw hw hclear hoff
      exact ih _ (hlt.trans_eq he) v (ht.trans hv) (fun x hx => (hext x hx).trans (ho x hx)) rfl
    · exact ⟨t,ht,fun x hx hb => hn ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩,ho⟩

end PaperB.Clear97

#print axioms PaperB.Clear97.batch_decrease98
#print axioms PaperB.Clear97.batch_finish98
#print axioms PaperB.Clear97.batch_choose98
#print axioms PaperB.Clear97.batch_progress98
