module
public import Safe105

@[expose] public section

/-! Only the count at a good output and its predecessors is needed.
The redraw touches at most a ball of radius three of short-list tests. -/
noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Boundary44 Spectral45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ}

def exceptional (G : Network V) (L : V → Finset C) (ℓ b : ℝ) (s : LState G L) :=
  (Fintype.card V:ℝ)/ℓ^16 < Rare44.mass (Frame45.short L b s)

def typical (G : Network V) (L : V → Finset C) (ℓ b : ℝ) :=
  Rare44.mass (exceptional G L ℓ b) ≤ 1/8 * Fintype.card (LState G L)

theorem prior (H : Frame G L ℓ b) (x z : V) (a : Option (Fin 0 × V × V)) (s t : LState G L)
    (hp : 0 < (centreDraw G L b x z a).P s t) :
    Rare44.mass (Frame45.short L b s) ≤ Rare44.mass (Frame45.short L b t) + (1 + exp ℓ)^3 := by
  have hoff := (Root44.support L (Cutoff45.lim b) (Shape45.U_indep G z z x) hp).1
  have he : ∀ y, ¬ Locality45.reach G 2 z y → s.1.val y = t.1.val y :=
    fun y hy => (hoff y fun hh => hy (Locality45.sites hh)).symm
  have hu := Locality45.short_eq (ℓ:=b) he
  have hsub : univ.filter (Frame45.short L b s) ⊆
      univ.filter (Frame45.short L b t) ∪ univ.filter (Locality45.reach G 3 z) := by
    intro y hy
    by_cases hr : Locality45.reach G 3 z y
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hr⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _, (hu y hr).mp (mem_filter.mp hy).2⟩)
  rw [Rare44.mass_eq_card,Rare44.mass_eq_card]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((Nat.cast_le.mpr (card_union_le _ _)).trans (by
      rw [Nat.cast_add]
      exact add_le_add le_rfl (WideVolume99.ball_card (exp ℓ) H.deg z 3)))

theorem safe_near (H : Frame G L ℓ b) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (s : LState G L)
    (hm : Rare44.mass (Frame45.short L b s) ≤
      (Fintype.card V:ℝ)/ℓ^16 + (1 + exp ℓ)^3) :
    Test G L ℓ b s := by
  obtain ⟨hd,hD,_⟩ := Resolve45.constants H.min
  obtain ⟨big,b₁,b₂⟩ := Margin45.margins H.min hn
  have hl : 1 ≤ ℓ := by linarith only [H.min]
  have hs : ((univ.filter (Frame45.short L b s)).card : ℝ) ≤
      2 * (Fintype.card V : ℝ) / ℓ^10 + (1 + exp ℓ)^3 := by
    rw [← Rare44.mass_eq_card]
    have hℓ : 0 < ℓ := by linarith
    refine hm.trans (add_le_add ?_ le_rfl)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide : 10 ≤ 16))).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have ht := Shrink45.step G (Frame45.short L b s) (exp ℓ) (Size45.D ℓ) hd hD big
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans b₁) he
  refine Spectral45.contract G (fun y => region G L ℓ b y s)
    (exp ℓ) (Size45.D ℓ) hd hD big ?_ hb
  simp only [first_level]
  refine (mul_le_mul_of_nonneg_left (ht.trans hs) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (100:ℝ) ≤ 500) (exp_pos _).le) (by positivity)).trans b₂

end High105
#print axioms High105.prior
#print axioms High105.safe_near
