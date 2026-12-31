module
public import Far48

@[expose] public section

/-! Geometry of a centre test with positive coefficient. All changed
sites are within six steps of z. Extra changes to the marked colour
and lists are allowed at x and its neighbours, respectively. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Locality45 Boundary44
open Shape45 Geometry45
namespace Reach48
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

theorem path (n : ℕ) (u w : V × V)
    (h : 0 < Levels44.walks (Cdir G x) n u w) :
    reach G n u.1 w.1 := by
  induction n generalizing u with
  | zero =>
    by_cases he : u = w
    · subst u; exact (reach_zero _ _ _).mpr rfl
    · simp [Levels44.walks, he] at h
  | succ n ih =>
    rw [Levels44.walks_succ] at h
    obtain ⟨j,hj,hh⟩ : ∃ j ∈ Cdir G x u, 0 < Levels44.walks (Cdir G x) n j w := by
      by_contra! h'
      exact not_lt_of_ge (sum_nonpos h') h
    obtain ⟨y,hy,hj⟩ := mem_image.mp hj
    have h1 : reach G 1 u.1 j.1 := by
      subst j
      exact step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp (I_mem G hy))
    rw [Nat.add_comm]
    exact Bridge48.join h1 (ih j hh)

lemma inside (H : Frame G L ℓ K) (a : Centre48.Index V)
    (hc : 0 < Centre48.coef H x z a) {y : V}
    (hy : y ∈ Graph48.block G x z a) : reach G 6 z y := by
  rcases a with _|⟨k,w⟩
  · exact Locality45.mono (by decide : 2 ≤ 6) (sites (u:=z) (p:=z) (x:=x) hy)
  · have h : 0 < Levels44.walks (Cdir G x) (k.val+1) (z,z) w := by
      change 0 < 2 / (Size45.D ℓ:ℝ) * (2 * (Size45.D ℓ:ℝ))⁻¹ ^ k.val *
        Levels44.walks (Cdir G x) (k.val+1) (z,z) w at hc
      exact pos_of_mul_pos_right hc (by positivity)
    exact Locality45.mono (by omega : (k.val+1)+2 ≤ 6)
      (Bridge48.join (path _ (z,z) w h) (sites (u:=w.1) (p:=w.2) (x:=x) hy))

omit [Fintype V] in
lemma same_level (P Q : V → Prop)
    (he : ∀ i, ¬ reach G 1 x i → ¬ reach G 7 z i → (P i ↔ Q i))
    (d n : ℕ) (i : V) (hx : ¬ reach G (1+n) x i) (hz : ¬ reach G (7+n) z i) :
    lev G.nb P d n i ↔ lev G.nb Q d n i := by
  induction n generalizing i with
  | zero => exact he _ hx hz
  | succ n ih =>
    have heq : (G.nb i).filter (lev G.nb P d n) = (G.nb i).filter (lev G.nb Q d n) :=
      filter_congr fun v hv => ih v (fun h => hx (step h hv)) (fun h => hz (step h hv))
    rw [lev_succ, lev_succ, heq]

/-- The states may be in different list spaces. -/
theorem agree (H : Frame G L ℓ K) (a : Centre48.Index V)
    (hc : 0 < Centre48.coef H x z a) (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Graph48.block G x z a → s.1.val y = t.1.val y)
    (i : V) (hi : Middle.outside (Near48.ball G 6 x) (Near48.ball G 12 z) i) :
    Centre45.region G L ℓ i s ↔ Centre45.region G L' ℓ i t := by
  have he (j : V) (hx : ¬ reach G 1 x j) (hz : ¬ reach G 7 z j) :
      Frame45.short L ℓ s j ↔ Frame45.short L' ℓ t j := by
    have eq : act L s j = act L' t j := by
      ext c
      simp only [act, mem_filter, hl _ hx]
      refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun h => ?_
      have hy : y ≠ x := fun h' => hx (step ((reach_zero _ _ _).mpr h'.symm) h)
      rw [hv y hy (fun h' => hz (step (inside H a hc h') h))]
    unfold Frame45.short
    rw [eq]
  have hx : ¬ reach G 6 x i := fun h => hi.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hz : ¬ reach G 12 z i := fun h => hi.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hi' n (hn : n ≤ 4+1) := same_level _ _ he (2 * Size45.D ℓ) n i
    (fun h => hx (Locality45.mono (by omega) h)) (fun h => hz (Locality45.mono (by omega) h))
  constructor
  · rintro ⟨n,h1,h2,h3⟩
    exact ⟨n,h1,h2,(hi' n h2).mp h3⟩
  · rintro ⟨n,h1,h2,h3⟩
    exact ⟨n,h1,h2,(hi' n h2).mpr h3⟩

end Reach48
#print axioms Reach48.inside
#print axioms Reach48.agree
