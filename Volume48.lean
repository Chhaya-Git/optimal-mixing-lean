module
public import Reach48

@[expose] public section

/-! Restoring lists near the marked site and changing any subset of a
centre block can increase the count by at most (d+1)^3. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Locality45 Shape45
namespace Volume48
set_option maxHeartbeats 1400000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

omit [Fintype V] in
lemma union_size (A : Finset V) (f : V → Finset V) {d : ℝ}
    (h : ∀ y, ((f y).card : ℝ) ≤ d) :
    ((A.biUnion f).card : ℝ) ≤ A.card * d := by
  calc
    _ ≤ ∑ y ∈ A, ((f y).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _y ∈ A, d := sum_le_sum fun y _ => h y
    _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [Fintype V] in
lemma U_size (H : Frame G L ℓ K) (g p x : V) :
    ((U G g p x).card : ℝ) ≤ exp ℓ ^ 2 := by
  have h : ∀ y, ((Y G g y).card : ℝ) ≤ exp ℓ :=
    fun y => (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (H.deg y)
  have hs : ((I G g p x).card : ℝ) ≤ exp ℓ :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset))).trans (H.deg g)
  rw [sq]
  exact (union_size (I G g p x) _ h).trans
    (mul_le_mul_of_nonneg_right hs (exp_pos _).le)

omit [Fintype V] in
lemma block_size (H : Frame G L ℓ K) (x z : V) (a : Centre48.Index V) :
    ((Graph48.block G x z a).card : ℝ) ≤ exp ℓ ^ 2 := by
  rcases a with _|⟨_,g,p⟩
  · exact U_size H z z x
  · exact U_size H g p x

theorem short_count (H : Frame G L ℓ K) (a : Centre48.Index V)
    (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Graph48.block G x z a → s.1.val y = t.1.val y) :
    ((univ.filter (Frame45.short L' ℓ t)).card : ℝ) ≤
      ((univ.filter (Frame45.short L ℓ s)).card : ℝ) + (1 + exp ℓ)^3 := by
  let X := Near48.ball G 1 x
  let A := Graph48.block G x z a
  let B := A.biUnion G.nb
  let R := univ.filter (Frame45.short L ℓ s)
  have hx : (X.card : ℝ) ≤ 1 + exp ℓ :=
    (Volume45.ball_card _ H.deg x 1).trans_eq (pow_one _)
  have hb : (B.card : ℝ) ≤ exp ℓ ^ 3 :=
    (union_size A G.nb H.deg).trans ((mul_le_mul_of_nonneg_right
      (block_size H x z a) (exp_pos _).le).trans_eq (pow_succ _ 2).symm)
  have incl : univ.filter (Frame45.short L' ℓ t) ⊆ R ∪ X ∪ B := by
    intro v h
    by_cases hB : v ∈ B
    · exact mem_union_right _ hB
    by_cases hX : reach G 1 x v
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hX⟩))
    have eq : act L s v = act L' t v := by
      ext c
      simp only [act, mem_filter, hl _ hX]
      refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => ?_
      have hy' : y ≠ x := fun e => hX (step ((reach_zero _ _ _).mpr e.symm) hy)
      rw [hv y hy' (fun h' => hB (mem_biUnion.mpr ⟨y,h',(G.sym _ _).mp hy⟩))]
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    unfold Frame45.short; rw [eq]; exact (mem_filter.mp h).2
  have hs : ((univ.filter (Frame45.short L' ℓ t)).card : ℝ) ≤
      ((R.card:ℝ) + X.card) + B.card := by
    exact_mod_cast (card_le_card incl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  change _ ≤ (R.card:ℝ) + _
  linarith only [hx, hb, hs, exp_pos ℓ, sq_nonneg (exp ℓ)]

end Volume48
#print axioms Volume48.short_count
