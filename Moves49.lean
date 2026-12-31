module
public import Telescope49
public import Matrix49

@[expose] public section

/-! Encode a marked change by forbidding its target at all neighbours
of the marked site. The source colour remains part of the state.
This avoids a pin with a short list at the marked vertex. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45
namespace Moves49
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} {x y z : V} {i : ↥(L x)}

def mark (G : Network V) (L : V → Finset C) (x : V) (i : ↥(L x)) (y : V) :=
  if y ∈ G.nb x then (L y).erase i.val else L y

abbrev Env (G : Network V) (L : V → Finset C) (x : V) (i : ↥(L x)) :=
  LState G (mark G L x i)

def src (s : Env G L x i) : LState G L :=
  ⟨s.1, fun y => by
    have h := s.2 y
    unfold mark at h
    split at h
    · exact (mem_erase.mp h).2
    · exact h⟩

omit [Fintype V] in
lemma allowed (s : Env G L x i) : i.val ∈ G.legal x s.1 := by
  rw [G.allowed]
  intro y hy
  have h := s.2 y
  rw [mark, ite_eq_left hy] at h
  exact (mem_erase.mp h).1.symm

def dst (s : Env G L x i) : LState G L :=
  ⟨G.paint x s.1 i.val, fun y => by
    by_cases h : y = x
    · subst y; rw [G.paint_at (allowed s)]; exact i.2
    · rw [G.paint_off _ _ h]; exact (src s).2 y⟩

omit [Fintype V] in
lemma dst_at (s : Env G L x i) : (dst s).1.val x = i.val := G.paint_at (allowed s)

omit [Fintype V] in
lemma dst_off (s : Env G L x i) (hy : y ≠ x) : (dst s).1.val y = s.1.val y :=
  G.paint_off _ _ hy

omit [Fintype V] [Fintype C] in
lemma mark_eq (i : ↥(L x)) (hy : ¬ reach G 1 x y) : mark G L x i y = L y :=
  ite_eq_right fun h => hy (step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp h))

def atSite (x : V) (s t : LState G L) : Prop := ∀ v, v ≠ x → t.1.val v = s.1.val v

omit [Fintype V] [Fintype C] in
lemma at_symm {s t : LState G L} (h : atSite x s t) : atSite x t s :=
  fun v hv => (h v hv).symm

lemma only_x (s : Env G L x i) : atSite x (src s) (dst s) := fun _ h => dst_off s h

lemma same {s t : LState G L} (h : atSite x s t) (e : y ∉ G.nb x) :
    act L t y = act L s y := by
  rw [act_eq, act_eq, G.legal_eq (s:=t.1) (t:=s.1) (x:=y) (fun v hv =>
    h v (fun eq => e ((G.sym x y).mpr (eq ▸ hv))))]

omit [Fintype C] in
lemma here (s : Env G L x i) : act (mark G L x i) s x = act L (src s) x := by
  simp only [act, mark, G.loopless, ite_false]
  rfl

omit [Fintype C] in
lemma there (s : Env G L x i) (h : y ∉ G.nb x) :
    act (mark G L x i) s y = act L (src s) y := by
  simp only [act, mark, h, ite_false]
  rfl

omit [Fintype V] in
/-- The one additional prohibited colour is included in the frame bound. -/
lemma frame (H : Frame G L ℓ K)
    (hb : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2) (x : V) (i : ↥(L x)) :
    Frame G (mark G L x i) ℓ K := by
  refine { H with bans := ?_ }
  intro y
  refine le_trans ?_ (hb y)
  have sub : univ \ mark G L x i y ⊆ insert i.val (univ \ L y) := by
    intro a ha
    simp only [mem_sdiff, mem_univ, true_and, mark] at ha ⊢
    by_cases e : a = i.val
    · exact mem_insert.mpr (.inl e)
    · refine mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_univ _, fun h => ha ?_⟩))
      split_ifs
      · exact mem_erase.mpr ⟨e,h⟩
      · exact h
  exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)

def choices (x : V) (s : LState G L) := univ.filter (atSite x s)

lemma mem_choices (x : V) (s t : LState G L) : t ∈ choices x s ↔ atSite x s t :=
  by simp [choices]

omit [Fintype V] [Fintype C] in
lemma same_colour {s t u : LState G L} (h : atSite x s t) (g : atSite x s u)
    (e : t.1.val x = u.1.val x) : t = u := by
  refine Subtype.ext (Subtype.ext (funext fun v => ?_))
  by_cases hv : v = x
  · subst v; exact e
  exact (h v hv).trans (g v hv).symm

lemma card (x : V) (s : LState G L) : (choices x s).card = (act L s x).card := by
  refine card_bij (fun t _ => t.1.val x) ?_ ?_ ?_
  · intro t ht
    rw [← same ((mem_choices _ _ _).mp ht) (G.loopless _)]
    exact mem_act_self _ _ _
  · intro t ht u hu e
    exact same_colour ((mem_choices _ _ _).mp ht) ((mem_choices _ _ _).mp hu) e
  · intro c hc
    rw [act_eq, mem_inter] at hc
    let t : LState G L := ⟨G.paint x s.1 c, fun y => by
      by_cases hy : y = x
      · subst y; rw [G.paint_at hc.2]; exact hc.1
      · rw [G.paint_off _ _ hy]; exact s.2 _⟩
    exact ⟨t, (mem_choices _ _ _).mpr (fun v hv => G.paint_off _ _ hv), G.paint_at hc.2⟩

/-- The change-of-variables identity for move counts. The source and
target may coincide, in which case all increments vanish. -/
theorem moves (x : V) (f : LState G L → LState G L → ℝ) :
    (∑ i : ↥(L x), ∑ s : Env G L x i, f (src s) (dst s)) =
      ∑ s, ∑ t ∈ choices x s, f s t := by
  rw [← Fintype.sum_sigma' (f:=fun i (s : Env G L x i) => f (src s) (dst s)),
    Finset.sum_sigma' (s:=univ) (t:=fun s => choices x s) (f:=f)]
  refine sum_bij (fun p _ => ⟨src p.2, dst p.2⟩) ?_ ?_ ?_ (fun p _ => rfl)
  · intro p _
    exact mem_sigma.mpr ⟨mem_univ _, (mem_choices _ _ _).mpr (only_x _)⟩
  · rintro ⟨i,s⟩ _ ⟨j,t⟩ _ h
    have eq : i = j := Subtype.ext ((dst_at s).symm.trans
      ((congrArg (fun p => p.2.1.val x) h).trans (dst_at t)))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun p => p.1.1) h))
  · rintro ⟨s,t⟩ ht
    have h : atSite x s t := (mem_choices _ _ _).mp (mem_sigma.mp ht).2
    let i : ↥(L x) := ⟨t.1.val x, t.2 x⟩
    let u : Env G L x i := ⟨s.1, fun y => by
      unfold mark
      split_ifs with hy
      · refine mem_erase.mpr ⟨?_,s.2 _⟩
        have e : y ≠ x := fun he => G.loopless _ (he ▸ hy)
        rw [← h y e]
        exact (t.1.2 _ _ hy).symm
      exact s.2 _⟩
    exact ⟨⟨i,u⟩, mem_univ _, by exact Sigma.ext rfl (heq_of_eq
      (same_colour (only_x u) h (dst_at u)))⟩

end Moves49
#print axioms Moves49.frame
#print axioms Moves49.moves
