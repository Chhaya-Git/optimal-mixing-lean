module
public import Resolve105

@[expose] public section

noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44
set_option maxHeartbeats 1800000

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ b : ℝ}

/-- Set the rows to zero where contraction fails. No comparison is
needed for a transition whose output lies in the exceptional set. -/
theorem rows_except (H : Frame G L ℓ b) (x : V) (E : LState G L → Prop)
    (hs : ∀ s, ¬ E s → Test G L ℓ b s)
    (hp : ∀ z a s t, 0 < (centreDraw G L b x z a).P s t → ¬ E t → Test G L ℓ b s) :
    ∃ (R : LState G L → V → V → ℝ) (w : V → LState G L → ℝ),
      (∀ s, ¬ E s → WideResolve99.Resolvent (kernel G L ℓ b s) (R s)) ∧
      (∀ z s, 0 ≤ w z s) ∧ (∀ s, ∑ z, w z s ≤ 1) ∧
      (∀ s z, w z s = R s x z / ∑ y, R s x y) ∧
      (∀ z a s t, 0 < (centreDraw G L b x z a).P s t → ¬ E t →
        w z t ≤ exp ℓ ^ 350 * w z s) := by
  obtain ⟨hd,hD,hDd,_⟩ := WideResolve99.constants H.min
  have hx : ∀ s : LState G L, ∃ Z : V → V → ℝ, (∀ u v, 0 ≤ Z u v) ∧
      (Test G L ℓ b s → WideResolve99.Resolvent (kernel G L ℓ b s) Z) := by
    intro s
    by_cases ht : Test G L ℓ b s
    · obtain ⟨Z,hZ⟩ := solve H s ht
      exact ⟨Z,hZ.nn,fun _ => hZ⟩
    · exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun h => (ht h).elim⟩
  choose R nn res using hx
  let w : V → LState G L → ℝ := fun z s => R s x z / ∑ y, R s x y
  refine ⟨R,w,fun s he => res s (hs s he),?_,?_,fun _ _ => rfl,?_⟩
  · exact fun z s => div_nonneg (nn s x z) (sum_nonneg (fun y _ => nn s x y))
  · intro s
    unfold w
    rw [← sum_div]
    by_cases h : (∑ z, R s x z) = 0
    · rw [h]; norm_num
    · rw [div_self h]
  intro z a s t hst ht
  have hu : ∀ y, ¬ Locality45.reach G 8 z y → (region G L ℓ b y s ↔ region G L ℓ b y t) :=
    fun y hy => local_edit x z a s t hst y (fun he => hy (Locality45.mono (by decide : 4 ≤ 8) he))
  have rs := res s (hp z a s t hst ht)
  have rt := res t (hs t ht)
  exact Compare45.compare G.nb (fun y => region G L ℓ b y s) (fun y => region G L ℓ b y t)
    (Locality45.reach G 8 z) (exp ℓ) (Size45.D ℓ) hd hD hu (R s) (R t)
    rs.nn rt.nn rs.upper rt.upper
    (Path45.lower G _ _ _ hd hD hDd _ rs.nn rs.left rs.right z)
    (Path45.lower G _ _ _ hd hD hDd _ rt.nn rt.left rt.right z)
    rs.left rs.right rt.left rt.right rs.sym rt.sym x z

end High105
#print axioms High105.rows_except
