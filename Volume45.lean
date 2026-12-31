module
public import Locality45

@[expose] public section

/-! # Volume of the short-list change after a central test

A central test changes short-list membership only within distance three
of one vertex, and that ball has at most `(1 + exp ℓ)^3` vertices.
-/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)
open Locality45 Frame45

namespace Volume45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C} {ℓ K : ℝ}

/-- Short-list membership agrees outside distance three of one vertex. -/
theorem short_local (x z : V) (a : Option (Fin 4 × V × V)) (s t : LState G L)
    (hp : 0 < (Rec45.centreDraw G L ℓ x z a).P s t) :
    ∃ u : V, ∀ y, ¬ reach G 3 u y → (Frame45.short L ℓ s y ↔ Frame45.short L ℓ t y) := by
  have key : ∀ {u p : V} {m : ℕ}, 0 < (experiment L (Shape45.U G u p x) m).P s t →
      ∀ y, ¬ reach G 3 u y → (Frame45.short L ℓ s y ↔ Frame45.short L ℓ t y) := by
    intro u p m hp y hy
    have hoff := (Root44.support L m (Shape45.U_indep G u p x) hp).1
    have he : ∀ y, ¬ reach G 2 u y → s.1.val y = t.1.val y :=
      fun y hy => (hoff y fun hh => hy (sites hh)).symm
    exact short_eq he y hy
  rcases a with _ | ⟨_,u,p⟩
  · exact ⟨z, key (u:=z) (p:=z) (m:=Cutoff45.lim ℓ) hp⟩
  · exact ⟨u, key (u:=u) (p:=p) (m:=Cutoff45.lim ℓ) hp⟩

/-- The ball of radius `n` has at most `(1 + d)^n` vertices. -/
theorem ball_card (d : ℝ) (hd : ∀ y, ((G.nb y).card : ℝ) ≤ d) (u : V) (n : ℕ) :
    ((univ.filter (reach G n u)).card : ℝ) ≤ (1 + d)^n := by
  induction n with
  | zero =>
    have : univ.filter (reach G 0 u) = {u} := by
      ext y; simp [reach_zero, eq_comm]
    rw [this]; simp
  | succ n ih =>
    set A := univ.filter (reach G n u)
    have hsub : univ.filter (reach G (n+1) u) ⊆ A ∪ A.biUnion G.nb := by
      intro y hy
      rcases (reach_succ G n u y).mp (mem_filter.mp hy).2 with h | ⟨v,hv,h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩, (G.sym _ _).mp hv⟩)
    have hb : ((A.biUnion G.nb).card : ℝ) ≤ A.card * d := by
      calc ((A.biUnion G.nb).card : ℝ) ≤ ∑ v ∈ A, ((G.nb v).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _v ∈ A, d := sum_le_sum fun v _ => hd v
        _ = A.card * d := by rw [sum_const, nsmul_eq_mul]
    have hd0 : 0 ≤ d := le_trans (Nat.cast_nonneg _) (hd u)
    calc ((univ.filter (reach G (n+1) u)).card : ℝ)
        ≤ ((A ∪ A.biUnion G.nb).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ A.card + (A.biUnion G.nb).card := by exact_mod_cast card_union_le _ _
      _ ≤ A.card * (1 + d) := by linarith
      _ ≤ (1 + d)^n * (1 + d) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + d)^(n+1) := (pow_succ _ _).symm

theorem prior (H : Frame G L ℓ K) (x z : V) (a : Option (Fin 4 × V × V)) (s t : LState G L)
    (hp : 0 < (Rec45.centreDraw G L ℓ x z a).P s t) :
    (((univ.filter (Frame45.short L ℓ s)).card : ℝ)) ≤
      ((univ.filter (Frame45.short L ℓ t)).card : ℝ) + (1 + exp ℓ)^3 := by
  obtain ⟨u, hu⟩ := short_local x z a s t hp
  have hsub : univ.filter (Frame45.short L ℓ s) ⊆
      univ.filter (Frame45.short L ℓ t) ∪ univ.filter (reach G 3 u) := by
    intro y hy
    by_cases hr : reach G 3 u y
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hr⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _, (hu y hr).mp (mem_filter.mp hy).2⟩)
  calc (((univ.filter (Frame45.short L ℓ s)).card : ℝ))
      ≤ ((univ.filter (Frame45.short L ℓ t) ∪ univ.filter (reach G 3 u)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (univ.filter (Frame45.short L ℓ t)).card + (univ.filter (reach G 3 u)).card := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith [ball_card (exp ℓ) H.deg u 3]

end Volume45

#print axioms Volume45.short_local
#print axioms Volume45.ball_card
#print axioms Volume45.prior
