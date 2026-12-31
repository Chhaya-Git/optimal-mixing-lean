module
public import Main149

@[expose] public section

/-! Deterministic deletion of sites missing a colour among their remaining
neighbours. No properness assumption is needed for the equivalence. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000

def coreAt150 {V : Type} [Fintype V] (G : Network V) {q : ℕ} (f : V → Fin q) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, ∀ i : Fin q, i ≠ f v →
    ∃ u ∈ S, u ∈ G.nb v ∧ f u = i

variable {V : Type} [Fintype V] {G : Network V} {q : ℕ} {f : V → Fin q}

def deletion150 (G : Network V) (f : V → Fin q) (k : V → ℕ) : Prop :=
  Function.Injective k ∧ (∀ v, k v < Fintype.card V) ∧
  ∀ v, ∃ i : Fin q, i ≠ f v ∧ ∀ u ∈ G.nb v, f u = i → k u < k v

def prefix150 (k : V → ℕ) (t : ℕ) : Finset V :=
  univ.filter (fun v => k v < t)

def removed150 (S : Finset V) (f : V → Fin q) (i : Fin q) : ℕ :=
  (S.filter fun v => f v = i).card

private theorem rank_sub150 (h : ¬ coreAt150 G f) (S : Finset V) :
    ∃ k : V → ℕ, (∀ v ∈ S, ∀ u ∈ S, k v = k u → v = u) ∧
      (∀ v ∈ S, k v < S.card) ∧
      ∀ v ∈ S, ∃ i : Fin q, i ≠ f v ∧ ∀ u ∈ G.nb v, u ∈ S → f u = i → k u < k v := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hn
    · subst S
      exact ⟨fun _ => 0, by simp⟩
    have hm : ∃ v ∈ S, ∃ i : Fin q, i ≠ f v ∧ ∀ u ∈ S, u ∈ G.nb v → f u ≠ i := by
      by_contra! hh
      exact h ⟨S,hn,hh⟩
    obtain ⟨x,hx,i,hi,hmiss⟩ := hm
    obtain ⟨k,hk,hb,hne⟩ := ih _ (erase_ssubset hx)
    refine ⟨fun v => if v = x then 0 else k v + 1,?_,?_,?_⟩
    · intro v hv u hu
      by_cases hvx : v = x
      · by_cases hux : u = x
        · exact fun _ => hvx.trans hux.symm
        simp [hvx,hux]
      by_cases hux : u = x
      · simp [hvx,hux]
      simp only [ite_eq_right hvx,ite_eq_right hux,Nat.add_right_cancel_iff]
      exact hk _ (mem_erase.mpr ⟨hvx,hv⟩) _ (mem_erase.mpr ⟨hux,hu⟩)
    · intro v hv
      dsimp only
      split
      · exact card_pos.mpr hn
      next hvx =>
        have hlt := hb v (mem_erase.mpr ⟨hvx,hv⟩)
        rw [card_erase_of_mem hx] at hlt
        omega
    · intro v hv
      by_cases hvx : v = x
      · subst v
        exact ⟨i,hi,fun u hu hus he => False.elim (hmiss u hus hu he)⟩
      obtain ⟨j,hj,ho⟩ := hne v (mem_erase.mpr ⟨hvx,hv⟩)
      refine ⟨j,hj,?_⟩
      intro u hu hus he
      simp only [ite_eq_right hvx]
      split
      · exact Nat.succ_pos _
      next hux => exact Nat.succ_lt_succ (ho u hu (mem_erase.mpr ⟨hux,hus⟩) he)

/-- Smaller ranks are deleted first. On the first vertex of any surviving
core the deletion rule would have no available witness. -/
theorem empty_iff150 : ¬ coreAt150 G f ↔ ∃ k : V → ℕ, deletion150 G f k := by
  constructor
  · intro h
    obtain ⟨k,hk,hb,hw⟩ := rank_sub150 h univ
    refine ⟨k,fun v u he => hk v (mem_univ _) u (mem_univ _) he,?_,?_⟩
    · exact fun v => (hb v (mem_univ v)).trans_eq card_univ
    intro v
    obtain ⟨i,hi,he⟩ := hw v (mem_univ _)
    exact ⟨i,hi,fun u hu => he u hu (mem_univ _)⟩
  rintro ⟨k,_,_,hw⟩ ⟨S,hs,hc⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image S k hs
  obtain ⟨i,hi,hmiss⟩ := hw x
  obtain ⟨u,hu,hnu,hui⟩ := hc x hx i hi
  exact (hmiss u hnu hui).not_ge (hmin u hu)

private theorem removed_succ150 {k : V → ℕ} (hk : Function.Injective k)
    (i : Fin q) (t : ℕ) :
    removed150 (prefix150 k (t+1)) f i ≤ removed150 (prefix150 k t) f i + 1 := by
  let A := fun t => (prefix150 k t).filter fun v => f v = i
  have hr (v) (hv : v ∈ A (t+1) \ A t) : k v = t := by
    have hm := mem_sdiff.mp hv
    have hl := (mem_filter.mp (mem_filter.mp hm.1).1).2
    have hu : ¬ k v < t := fun h =>
      hm.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hm.1).2⟩)
    omega
  have hi : (A (t+1) \ A t).card ≤ 1 := card_le_one.mpr fun v hv u hu =>
    hk ((hr v hv).trans (hr u hu).symm)
  change (A (t+1)).card ≤ (A t).card + 1
  have h := card_le_card_sdiff_add_card (s := A (t+1)) (t := A t)
  omega

/-- At every prefix, each deleted vertex misses some alternative colour
among its neighbours outside the prefix. -/
theorem prefix_missing150 {k : V → ℕ} (hk : deletion150 G f k) (t : ℕ) :
    ∀ v ∈ prefix150 k t, ∃ i : Fin q, i ≠ f v ∧
      ∀ u ∈ G.nb v, u ∉ prefix150 k t → f u ≠ i := by
  intro v hv
  obtain ⟨i,hi,hu⟩ := hk.2.2 v
  exact ⟨i,hi,fun u h hne he =>
    hne (mem_filter.mpr ⟨mem_univ _, (hu u h he).trans (mem_filter.mp hv).2⟩)⟩

/-- For any full deletion order, stop as soon as a class reaches its
prescribed number of deletions. It suffices that one threshold be reachable. -/
theorem first_hit150 {k : V → ℕ} (hk : deletion150 G f k) (r : Fin q → ℕ)
    (hr : ∀ i, 0 < r i) (ha : ∃ i, r i ≤ removed150 univ f i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Fintype.card V ∧
      (∀ s < t, ∀ i, removed150 (prefix150 k s) f i < r i) ∧
      (∀ i, removed150 (prefix150 k t) f i ≤ r i) ∧
      ∃ i, removed150 (prefix150 k t) f i = r i := by
  let P (t : ℕ) := ∃ i, r i ≤ removed150 (prefix150 k t) f i
  have htop : P (Fintype.card V) := by
    have hpre : prefix150 k (Fintype.card V) = univ :=
      filter_true_of_mem (fun v _ => hk.2.1 v)
    simpa only [P,hpre] using ha
  have hit : ∃ t, P t := ⟨_,htop⟩
  let t := Nat.find hit
  obtain ⟨i,hi⟩ := (show P t from Nat.find_spec hit)
  have ht : 0 < t := by
    by_contra! h
    have he : t = 0 := by omega
    have h0 : removed150 (prefix150 k t) f i = 0 := by simp [he,prefix150,removed150]
    exact (hr i).not_ge (hi.trans h0.le)
  have hprev : ∀ s < t, ∀ j, removed150 (prefix150 k s) f j < r j :=
    fun _ hs j => lt_of_not_ge fun h => Nat.find_min hit hs ⟨j,h⟩
  have hnow (j : Fin q) : removed150 (prefix150 k t) f j ≤ r j := by
    have hstep := removed_succ150 (f:=f) hk.1 j (t-1)
    rw [Nat.sub_add_cancel ht] at hstep
    exact hstep.trans (hprev (t-1) (by omega) j)
  exact ⟨t,ht,Nat.find_min' hit htop,hprev,hnow,i,le_antisymm (hnow i) hi⟩

theorem stop150 [Nonempty (Fin q)] (h : ¬ coreAt150 G f) (r : Fin q → ℕ)
    (hr : ∀ i, 0 < r i) (ha : ∀ i, r i ≤ removed150 univ f i) :
    ∃ S : Finset V, (∀ i, removed150 S f i ≤ r i) ∧
      (∃ i, removed150 S f i = r i) ∧
      ∀ v ∈ S, ∃ i : Fin q, i ≠ f v ∧ ∀ u ∈ G.nb v, u ∉ S → f u ≠ i := by
  obtain ⟨k,hk⟩ := empty_iff150.mp h
  obtain ⟨a⟩ := (inferInstance : Nonempty (Fin q))
  obtain ⟨t,_,_,_,hbound,hhit⟩ := first_hit150 hk r hr ⟨a,ha a⟩
  exact ⟨prefix150 k t,hbound,hhit,prefix_missing150 hk t⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.empty_iff150
#print axioms PaperB.Overlap107.prefix_missing150
#print axioms PaperB.Overlap107.first_hit150
#print axioms PaperB.Overlap107.stop150
